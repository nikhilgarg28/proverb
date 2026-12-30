//! Instantiate the side conditions of coerce.match at a call. The
//! comparison runs before a proof hole is offered to proof search.
//! Replay reconstructs the same obligations from the types and facts.
use super::{At, Context, Side, Step, Ty};
use crate::chapter13::{
    LogicalTy, Tm,
    context::RProj,
    kernel::{self as k, Inst, Kernel},
    lookup::declared,
    terms::{Terms, View, mk, shift},
};
use proverb_store::terms::Store;

pub(in crate::chapter13) const COERCES: &str = "foundation::mem::coerces";
pub(in crate::chapter13) const TAKES: &str = "foundation::mem::takes";
pub(in crate::chapter13) const RETURNS: &str = "foundation::mem::returns";
pub(in crate::chapter13) const SAME: &str = "foundation::mem::same_parts";

type Scope = [(String, LogicalTy)];

fn prop(t: &LogicalTy) -> Option<Tm> {
    if let LogicalTy::Ty { r#type } = t {
        Some(*r#type)
    } else {
        None
    }
}

fn fact_keys(st: &Store, scope: &Scope, p: Tm) -> Option<(bool, Tm, Tm)> {
    if let Some(args) = mk::args_of::<16>(st, p, COERCES) {
        return Some((false, args[4], args[12]));
    }
    // same_type gives an iff. Only its true arm has the equality.
    let eq = if let Some([forward, _]) = mk::args_of(st, p, "And") {
        let View::Pi { domain, body } = st.tm_view(forward) else {
            return None;
        };
        let [kind, x, truth] = mk::args_of(st, domain, "Eq")?;
        if mk::as_const(st, kind) != Some("Bool")
            || mk::as_const(st, truth) != Some("Bool.true")
            || !scope
                .iter()
                .filter_map(|(_, t)| prop(t))
                .any(|h| matches!(st.tm_view(h),View::IsBool{t,value:true} if t==x) || h == domain)
        {
            return None;
        }
        body
    } else {
        p
    };
    let [kind, a, b] = mk::args_of(st, eq, "Eq")?;
    if mk::as_const(st, kind) != Some("TypeId") {
        return None;
    }
    let key = |t| mk::args_of::<9>(st, t, "foundation::marker::typeid").map(|xs| xs[4]);
    Some((true, key(a)?, key(b)?))
}

#[derive(Default)]
struct Pairs {
    equal: Vec<(Ty, Ty)>,
    known: Vec<(Ty, Ty)>,
}

fn pairs(ctx: &mut At<'_, '_>, scope: &Scope, a: &Ty, b: &Ty) -> Pairs {
    let facts: Vec<_> = scope
        .iter()
        .filter_map(|(_, t)| {
            let p = prop(t)?;
            Some((p, fact_keys(ctx.store, scope, p)?))
        })
        .collect();
    if facts.is_empty() {
        return Default::default();
    }
    let mut keys = vec![];
    for outer in [a, b] {
        let mut ty = outer.clone();
        loop {
            let key = ctx.kernel.exact(ctx.store, &ty);
            if keys.iter().any(|(_, u)| u == &ty) {
                break;
            }
            keys.push((key, ty.clone()));
            ty = match ty {
                Ty::Array { elem, .. } | Ty::Slice { elem } => *elem,
                _ => match ctx.field(&ty) {
                    Some(f) => f,
                    None => break,
                },
            };
        }
    }
    let find = |t| keys.iter().find(|(k, _)| *k == t).map(|(_, u)| u.clone());
    let (mut equal, mut known) = (vec![], vec![]);
    for (p, (same, left, right)) in facts {
        let (Some(x), Some(y)) = (find(left), find(right)) else {
            continue;
        };
        if same {
            equal.push((x, y));
        } else {
            // The keys locate the candidate types. They do not justify
            // substituting a different snapshot, model or layout.
            let expected = Rules {
                module: ctx.module,
                k: ctx.kernel,
                st: ctx.store,
                loan: false,
            }
            .relation(COERCES, &x, &y, &[]);
            if p == expected || ctx.kernel.same(ctx.store, scope, &p, &expected) {
                known.push((x, y));
            }
        }
    }
    Pairs { equal, known }
}

fn positive_stride(t: &Ty) -> bool {
    match t {
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::Ptr { .. } => true,
        Ty::Array {
            elem,
            len: super::Len::Lit { n },
        } => *n > 0 && positive_stride(elem),
        _ => false,
    }
}

fn elem(a: &Ty) -> Option<&Ty> {
    match a {
        Ty::Array { elem, .. } | Ty::Slice { elem } => Some(elem),
        _ => None,
    }
}

pub(in crate::chapter13) fn all(st: &mut Store, goals: Vec<Tm>) -> Tm {
    goals
        .into_iter()
        .rev()
        .reduce(|tail, x| k::and_prop(st, x, tail))
        .unwrap_or_else(|| mk::c(st, "True", &[]))
}

fn each_index(st: &mut Store, n: Tm, body: Tm) -> Tm {
    let i = mk::bound(st, 0);
    let len = shift(st, n, 1);
    let bound = k::nat_lt(st, i, len);
    let inner = mk::pi(st, bound, body);
    let nat = mk::c(st, "Nat", &[]);
    mk::pi(st, nat, inner)
}

// A snapshot built under one binder per proof field. Keep the obligations
// separate so a missing earlier guard cannot make the outer one vacuous.
struct Built {
    value: Tm,
    binders: Vec<Tm>,
}

impl Built {
    fn new(value: Tm) -> Self {
        Self {
            value,
            binders: vec![],
        }
    }
}

struct Rules<'a, 'p> {
    module: Option<&'a str>,
    loan: bool,
    k: &'a Kernel<'p>,
    st: &'a mut Store,
}

pub(in crate::chapter13) fn repeat_image(
    k: &Kernel<'_>,
    st: &mut Store,
    a: &Ty,
    b: &Ty,
    x: Tm,
    y: Tm,
) -> Option<Tm> {
    Rules {
        k,
        st,
        module: None,
        loan: false,
    }
    .pointwise(None, a, b, x, y)
}

impl Rules<'_, '_> {
    fn field(&mut self, t: &Ty) -> Option<(String, Ty, bool)> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let d = declared(&self.k.program.structs, name)?;
        let i = d.coerce_field?;
        let (f, u) = self.k.fields_of_named(self.st, t)?.get(i)?.clone();
        Some((f, u, !d.proofs.is_empty()))
    }

    // coerce.match, steps 1 and 4. Each proposition must hold under
    // the previous proof fields. Use their bound variables in the
    // snapshot passed to the next guard, including under array indices.
    fn construct(&mut self, t: &Ty, mut built: Built, goals: &mut Vec<Tm>) -> Option<Built> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let d = declared(&self.k.program.structs, name)?;
        let mut values = vec![];
        for (i, (f, ty)) in self.k.fields_of_named(self.st, t)?.into_iter().enumerate() {
            let v = if Some(i) == d.coerce_field {
                built.value
            } else if d.proofs.contains(&f) {
                let Ty::Logical { ty: ty0, .. } = ty else {
                    return None;
                };
                let inst = Inst::fields(values.iter().map(|(f, v)| (f, *v)));
                let p = prop(&self.k.subst(self.st, &inst, &ty0))?;
                goals.push(
                    built
                        .binders
                        .iter()
                        .rev()
                        .fold(p, |body, dom| mk::pi(self.st, *dom, body)),
                );
                built.binders.push(p);
                built.value = shift(self.st, built.value, 1);
                for (_, term) in &mut values {
                    *term = shift(self.st, *term, 1);
                }
                mk::bound(self.st, 0)
            } else {
                self.k.tuple(self.st, &ty, vec![])
            };
            values.push((f, v));
        }
        built.value = self.k.struct_(self.st, t, &values);
        Some(built)
    }

    /// Construct the same opaque relation at the element or field types.
    fn relation(&mut self, name: &str, a: &Ty, b: &Ty, values: &[Tm]) -> Tm {
        let args = self
            .k
            .type_var_terms(self.st, &[("A".into(), a.clone()), ("B".into(), b.clone())]);
        let head = mk::c(self.st, name, &[]);
        mk::apps(
            self.st,
            head,
            args.into_iter()
                .map(|(_, v)| v)
                .chain(values.iter().copied()),
        )
    }

    fn length(&mut self, t: &Ty, x: Tm) -> Option<Tm> {
        match t {
            Ty::Array { len, .. } => Some(self.k.len_of(self.st, len)),
            Ty::Slice { .. } => Some(self.k.count(self.st, t, &x)),
            _ => None,
        }
    }

    /// Under an index and its bound proof, the element at that index.
    fn element(&mut self, a: &Ty, x: Tm) -> Tm {
        let x = shift(self.st, x, 2);
        let i = mk::bound(self.st, 1);
        let h = mk::bound(self.st, 0);
        self.k.elem(self.st, a, &x, &i, h)
    }

    // The structural result and the directional introduction use the
    // same binders. Only the relation between the two elements differs.
    fn pointwise(&mut self, rest: Option<&Step>, a: &Ty, b: &Ty, x: Tm, y: Tm) -> Option<Tm> {
        let (t, u) = (elem(a)?, elem(b)?);
        let (n, m) = (self.length(a, x)?, self.length(b, y)?);
        let left = self.element(a, x);
        let left = shift(self.st, left, 1);
        let y = shift(self.st, y, 3);
        let i = mk::bound(self.st, 2);
        let h = mk::bound(self.st, 0);
        let right = self.k.elem(self.st, b, &y, &i, h);
        let parts = match rest {
            Some(step) => self.corresponding(step, t, u, left, right)?,
            None => self.relation(super::super::protection::RELATION, t, u, &[left, right]),
        };
        let i = mk::bound(self.st, 1);
        let limit = shift(self.st, m, 2);
        let bound = k::nat_lt(self.st, i, limit);
        let body = mk::pi(self.st, bound, parts);
        let each = each_index(self.st, n, body);
        let nat = mk::c(self.st, "Nat", &[]);
        let len = k::eq(self.st, nat, m, n);
        Some(k::and_prop(self.st, len, each))
    }

    /// Facts about a conversion's result. Each projection uses a proof of
    /// its own bound, including the flat index of a group.
    fn corresponding(&mut self, step: &Step, a: &Ty, b: &Ty, x: Tm, y: Tm) -> Option<Tm> {
        let st = &mut *self.st;
        match step {
            Step::Identical | Step::TypeId => {
                let ty = self.k.image(st, a);
                if matches!(step, Step::TypeId) && ty != self.k.image(st, b) {
                    return Some(self.relation(SAME, a, b, &[x, y]));
                }
                Some(k::eq(st, ty, x, y))
            }
            Step::Record => {
                let left = self.k.fields_of_named(st, a)?;
                let right = self.k.fields_of_named(st, b)?;
                if left.len() != right.len() {
                    return None;
                }
                let mut goals = Vec::with_capacity(left.len());
                for ((f, t), (g, u)) in left.into_iter().zip(right) {
                    let v = self.k.part(st, &x, &RProj::Field(f));
                    let w = self.k.part(st, &y, &RProj::Field(g));
                    // The introduction already checked authority and totality.
                    // Preserve the stronger equality for an intact field.
                    let (t, v, w) = if t == u {
                        (t, v, w)
                    } else {
                        let mut at = At {
                            kernel: self.k,
                            store: st,
                            module: self.module,
                            equal: &[],
                            known: &[],
                        };
                        let mut project = |t: Ty, v| {
                            if let Some((f, u)) = at.total_field(&t) {
                                (u, at.kernel.part(at.store, &v, &RProj::Field(f)))
                            } else {
                                (t, v)
                            }
                        };
                        let (t, v) = project(t, v);
                        let (u, w) = project(u, w);
                        if t != u {
                            return None;
                        }
                        (t, v, w)
                    };
                    let ty = self.k.image(st, &t);
                    goals.push(k::eq(st, ty, v, w));
                }
                Some(all(st, goals))
            }
            Step::Fact => Some(self.relation(SAME, a, b, &[x, y])),
            Step::Field(Side::Source, rest) => {
                let (f, t, _) = self.field(a)?;
                let v = self.k.part(self.st, &x, &RProj::Field(f));
                self.corresponding(rest, &t, b, v, y)
            }
            Step::Field(Side::Target, rest) => {
                let (f, u, _) = self.field(b)?;
                let w = self.k.part(self.st, &y, &RProj::Field(f));
                self.corresponding(rest, a, &u, x, w)
            }
            Step::Elements(rest) => self.pointwise(Some(rest), a, b, x, y),
            Step::Group(side, width, rest) => {
                let join = *side == Side::Source;
                let (g, f, grid, flat) = if join { (a, b, x, y) } else { (b, a, y, x) };
                let row_ty = elem(g)?;
                let (t, u) = (elem(row_ty)?, elem(f)?);
                let width = k::len_term(st, width);
                let rows = self.length(g, grid)?;
                let count = self.length(f, flat)?;
                let row = self.element(g, grid);
                let v = self.element(row_ty, row);
                // Under i, hi, j, hj the flat index is i * width + j.
                let st = &mut *self.st;
                let i = mk::bound(st, 3);
                let j = mk::bound(st, 1);
                let stride = shift(st, width, 4);
                let off = k::nat_op(st, "Nat.mul", i, stride);
                let idx = k::nat_op(st, "Nat.add", off, j);
                let limit = shift(st, count, 4);
                let bound = k::nat_lt(st, idx, limit);
                let flat = shift(st, flat, 5);
                let idx = shift(st, idx, 1);
                let proof = mk::bound(st, 0);
                let w = self.k.elem(st, f, &flat, &idx, proof);
                let v = shift(st, v, 1);
                let (t, u, v, w) = if join { (t, u, v, w) } else { (u, t, w, v) };
                let parts = self.corresponding(rest, t, u, v, w)?;
                let body = mk::pi(self.st, bound, parts);
                let each = each_index(self.st, width, body);
                let each = each_index(self.st, rows, each);
                let total = k::nat_op(self.st, "Nat.mul", rows, width);
                let nat = mk::c(self.st, "Nat", &[]);
                let len = k::eq(self.st, nat, count, total);
                Some(k::and_prop(self.st, len, each))
            }
        }
    }

    // A cut needs each source element once. Joining also descends
    // through the rows. Skip vacuous goals when no guards are present.
    fn each_condition(
        &mut self,
        step: &Step,
        a: &Ty,
        b: &Ty,
        outer: &Ty,
        x: Tm,
        width: Option<Tm>,
    ) -> Option<Option<Tm>> {
        // Try replay without an element first. A proof field, a
        // supplied relation or a slice count needs its value and
        // stops that pass. If the step produced no obligations, no
        // indexed term (or discarded constructor) is needed.
        let mut sub = Vec::new();
        if self.conditions(TAKES, step, a, b, None, &mut sub).is_some() && sub.is_empty() {
            return Some(None);
        }
        sub.clear();
        let count = self.length(outer, x)?;
        let mut v = self.element(outer, x);
        if width.is_some() {
            v = self.element(elem(outer)?, v);
        }
        self.conditions(TAKES, step, a, b, Some(v), &mut sub)?;
        if sub.is_empty() {
            return Some(None);
        }
        let mut body = all(self.st, sub);
        if let Some(n) = width {
            body = each_index(self.st, n, body);
        }
        Some(Some(each_index(self.st, count, body)))
    }

    fn conditions(
        &mut self,
        kind: &str,
        step: &Step,
        a: &Ty,
        b: &Ty,
        x: Option<Tm>,
        goals: &mut Vec<Tm>,
    ) -> Option<Option<Built>> {
        let st = &mut *self.st;
        match step {
            Step::Identical => Some(x.map(Built::new)),
            Step::TypeId | Step::Record => Some(None),
            Step::Fact => {
                if kind == TAKES && x.is_none() {
                    return None;
                }
                if kind != COERCES {
                    goals.push(self.relation(kind, a, b, x.as_slice()));
                }
                Some(None)
            }
            Step::Field(Side::Source, rest) => {
                let (f, t, guard) = self.field(a)?;
                if guard && kind == RETURNS {
                    return None;
                }
                let part = x.map(|v| self.k.part(self.st, &v, &RProj::Field(f)));
                self.conditions(kind, rest, &t, b, part, goals)
            }
            Step::Field(Side::Target, rest) => {
                let (_, u, guard) = self.field(b)?;
                let v = self.conditions(kind, rest, a, &u, x, goals)?;
                if kind != TAKES {
                    return Some(None);
                }
                if guard && v.is_none() {
                    let x = x?;
                    let var = mk::bound(self.st, 0);
                    let mut guards = vec![];
                    self.construct(b, Built::new(var), &mut guards)?;
                    let source = shift(self.st, x, 1);
                    let premise = self.relation(SAME, a, &u, &[source, var]);
                    let body = all(self.st, guards);
                    let body = shift(self.st, body, 1);
                    let implication = mk::pi(self.st, premise, body);
                    let image = self.k.image(self.st, &u);
                    goals.push(mk::pi(self.st, image, implication));
                    return Some(None);
                }
                match v {
                    Some(v) => self.construct(b, v, goals).map(Some),
                    None => Some(None),
                }
            }
            Step::Elements(rest) => {
                let (t, u) = match (a, b) {
                    (Ty::Array { elem: t, .. }, Ty::Array { elem: u, .. })
                    | (Ty::Slice { elem: t }, Ty::Slice { elem: u }) => (t, u),
                    _ => return None,
                };
                if let Some(x) = x {
                    goals.extend(self.each_condition(rest, t, u, a, x, None)?);
                } else {
                    self.conditions(kind, rest, t, u, None, goals)?;
                }
                Some(None)
            }
            Step::Group(side, n, rest) => {
                let (outer, flat) = if *side == Side::Source {
                    (a, b)
                } else {
                    (b, a)
                };
                let (leaf, _, elem) = super::group(outer, flat)?;
                let n = k::len_term(st, n);
                if kind == COERCES {
                    let zero = k::nat(st, 0);
                    goals.push(k::nat_lt(st, zero, n));
                    if let (Ty::Array { len: m, .. }, Ty::Array { len: l, .. }) = (outer, flat) {
                        let (m, l) = (k::len_term(st, m), k::len_term(st, l));
                        let size = k::nat_op(st, "Nat.mul", m, n);
                        let nat = mk::c(st, "Nat", &[]);
                        goals.push(k::eq(st, nat, size, l));
                    }
                } else if kind == TAKES && matches!(a, Ty::Slice { .. }) {
                    let count = self.k.count(st, a, &x?);
                    if *side == Side::Target {
                        let rem = k::nat_op(st, "Nat.mod", count, n);
                        let zero = k::nat(st, 0);
                        let nat = mk::c(st, "Nat", &[]);
                        goals.push(k::eq(st, nat, rem, zero));
                    } else if !self.loan || !positive_stride(leaf) {
                        let total = k::nat_op(st, "Nat.mul", count, n);
                        let max = k::nat(st, (1u128 << self.k.usize()) - 1);
                        goals.push(k::nat_le(st, total, max));
                    }
                }
                let (t, u) = if *side == Side::Source {
                    (leaf, elem)
                } else {
                    (elem, leaf)
                };
                if let Some(x) = x {
                    goals.extend(self.each_condition(
                        rest,
                        t,
                        u,
                        a,
                        x,
                        (*side == Side::Source).then_some(n),
                    )?);
                } else {
                    self.conditions(kind, rest, t, u, None, goals)?;
                }
                Some(None)
            }
        }
    }
}

/// Only a real reference has the trusted bound on its storage.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::chapter13) enum Position<'a> {
    Need,
    Borrowed(&'a str, &'a str, &'a str),
    Result,
}

pub(in crate::chapter13) struct Call<'a> {
    pub inst: &'a Inst,
    pub position: Position<'a>,
}

pub(in crate::chapter13) fn entry(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    scope: &Scope,
    call: Call<'_>,
    want: &LogicalTy,
    mismatch: &mut Option<String>,
) -> Option<LogicalTy> {
    let mut term = prop(want)?;
    let mut domains = vec![];
    while let View::Pi { domain, body } = st.tm_view(term) {
        domains.push(domain);
        term = body;
    }
    let View::App { f, .. } = st.tm_view(term) else {
        return None;
    };
    let kind = match mk::as_const(st, f)? {
        COERCES => COERCES,
        TAKES => TAKES,
        RETURNS => RETURNS,
        SAME => SAME,
        super::super::common::AT => super::super::common::AT,
        _ => return None,
    };
    if (call.position == Position::Result) != (kind == SAME) {
        return None;
    }
    let (_, args) = mk::spine(st, term);
    let mut find = |key: Tm| {
        call.inst
            .types
            .iter()
            .find(|(_, t)| k.exact(st, t) == key)
            .map(|(_, t)| t)
    };
    let (a, b) = (find(*args.get(4)?)?, find(*args.get(12)?)?);
    // A wrapper can pass on a bound from an actual incoming loan.
    // Do not lend that bound to an arbitrary logical snapshot or to
    // the result of the borrow, even at the same type.
    let loan = match call.position {
        Position::Borrowed(x, param, target)
            if domains.is_empty() && kind == TAKES && args.len() == 17 =>
        {
            call.inst
                .types
                .iter()
                .find(|(n, _)| n == param)
                .is_some_and(|(_, t)| t == a)
                && call
                    .inst
                    .types
                    .iter()
                    .find(|(n, _)| n == target)
                    .is_some_and(|(_, t)| t == b)
                && call
                    .inst
                    .terms
                    .iter()
                    .find(|(n, _)| n == x)
                    .is_some_and(|(_, v)| *v == args[16])
        }
        _ => false,
    };
    if let Position::Borrowed(_, from, to) = call.position
        && kind == TAKES
        && domains.len() == 1
        && call.inst.types.iter().any(|(n, t)| n == to && t == a)
        && call.inst.types.iter().any(|(n, t)| n == from && t == b)
    {
        *mismatch =
            Some("cannot restore the source after every replacement through this view".into());
    }
    let close = |st: &mut Store, body: Tm| {
        let ty = domains.iter().rev().fold(body, |p, d| mk::pi(st, *d, p));
        LogicalTy::Ty { r#type: ty }
    };
    // A direct slice type and a substitution into a generic signature
    // can have different dictionary terms. Reuse the exact fact first,
    // otherwise ask the kernel to compare the entire application.
    if kind != SAME {
        for (_, ty) in scope {
            let Some(fact) = prop(ty) else { continue };
            let View::App { f: head, .. } = st.tm_view(fact) else {
                continue;
            };
            if head != f {
                continue;
            }
            let (_, given) = mk::spine(st, fact);
            if given.len() == args.len()
                && args[4] == given[4]
                && args[12] == given[12]
                && (term == fact || k.same(st, scope, &term, &fact))
            {
                return Some(close(st, fact));
            }
        }
    }
    if kind == super::super::common::AT {
        let condition = super::super::common::at(k, st, module, a, b, *args.get(16)?)?;
        return Some(close(st, condition));
    }
    let mut ctx = At {
        kernel: k,
        store: st,
        module,
        equal: &[],
        known: &[],
    };
    let Pairs { equal, known } = pairs(&mut ctx, scope, a, b);
    let mut ctx = At {
        kernel: k,
        store: st,
        module,
        equal: &equal,
        known: &known,
    };
    let step = match super::propose(&mut ctx, a, b) {
        Some(step) => step,
        None => {
            if kind == COERCES {
                let (x, y) =
                    super::mismatch(&mut ctx, a, b).unwrap_or_else(|| (a.clone(), b.clone()));
                let left = crate::chapter13::print::ty(st, &x);
                let right = crate::chapter13::print::ty(st, &y);
                let mut why = format!("the inner types `{left}` and `{right}` do not match");
                // A hidden field stops the comparison before its type can
                // be used. Name the boundary without revealing that type.
                for ty in [&x, &y] {
                    if let Ty::Named { name, .. } = ty
                        && let Some(d) = declared(&k.program.structs, name)
                        && let Some(i) = d.coerce_field
                        && let Some((field, _)) = d.fields.get(i)
                        && !k.destructible(ty, module)
                    {
                        why = format!(
                            "{why}. Coercion through `{field}` requires access to all fields of `{name}`"
                        );
                        break;
                    }
                }
                *mismatch = Some(why);
            }
            return None;
        }
    };
    let mut goals = vec![];
    if kind == SAME {
        if matches!(step, Step::Fact) {
            return None;
        }
        let q = Rules {
            k,
            st,
            loan,
            module,
        }
        .corresponding(&step, a, b, *args.get(16)?, *args.get(17)?)?;
        return Some(close(st, q));
    } else {
        let x = args.get(16).copied();
        Rules {
            k,
            st,
            loan,
            module,
        }
        .conditions(kind, &step, a, b, x, &mut goals)?;
    }
    let ty = all(st, goals);
    Some(close(st, ty))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::Program;

    #[test]
    fn the_exact_keys_alone_do_not_establish_the_other_fourteen_arguments() {
        let p = Program::default();
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        let mut ctx = At {
            kernel: &k,
            store: &mut st,
            module: None,
            equal: &[],
            known: &[],
        };
        let original = Rules {
            module: None,
            k: &k,
            st: ctx.store,
            loan: false,
        }
        .relation(COERCES, &Ty::Bool, &Ty::Char, &[]);
        let (head, args) = mk::spine(ctx.store, original);
        let mut given = |value| {
            let scope = [("candidate".into(), LogicalTy::Ty { r#type: value })];
            pairs(&mut ctx, &scope, &Ty::Bool, &Ty::Char).known
        };
        assert_eq!(given(original), [(Ty::Bool, Ty::Char)]);
        for i in 0..16 {
            let mut wrong = args.clone();
            wrong[i] = mk::var(ctx.store, "wrong");
            let fake = mk::apps(ctx.store, head, wrong);
            let scope = [("candidate".into(), LogicalTy::Ty { r#type: fake })];
            assert!(
                pairs(&mut ctx, &scope, &Ty::Bool, &Ty::Char)
                    .known
                    .is_empty(),
                "argument {i}"
            );
        }
    }
}
