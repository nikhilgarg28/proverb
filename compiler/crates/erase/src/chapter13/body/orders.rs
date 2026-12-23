//! Project only syntactically exact Core orders. Variable names in logical
//! terms denote snapshots, which need not equal the current mutable slot.
use super::*;
use c::terms::{Terms, View};
use proverb_store::terms::Store;

#[derive(Default)]
pub(super) struct Projection<'p> {
    pub(super) sig: Option<&'p c::FnSig>,
    // A non-entry use of a parameter snapshot requires stability throughout
    // the function. Resolve once the full statement arena is available.
    pending: Vec<(StmtId, LocalId)>,
}

impl Projection<'_> {
    pub(super) fn finish(&self, stmts: &mut [Stmt], params: &[Param]) {
        if self.pending.is_empty() {
            return;
        }
        let mut changed = std::collections::HashSet::new();
        let mut touch = |p: &Place| {
            if let Root::Local(l) = p.root {
                changed.insert(l);
            }
        };
        for s in stmts.iter() {
            if let Stmt::Assign(dst, v) = s {
                touch(dst);
                match v {
                    Value::Address(p) => touch(p),
                    Value::Call(_, args) | Value::CallPtr(_, args) => {
                        for a in args {
                            if let Arg::Mutable(p) = a {
                                touch(p);
                            }
                        }
                    }
                    _ => (),
                }
            }
        }
        let mut dropped = vec![false; stmts.len()];
        for &(id, l) in &self.pending {
            if changed.contains(&l) || !params.iter().any(|a| a.local == l && a.mode == Mode::Value)
            {
                dropped[id.0] = true;
                stmts[id.0] = Stmt::Block(vec![]);
            }
        }
        if dropped.contains(&true) {
            for s in stmts {
                if let Stmt::Block(items) = s {
                    items.retain(|i| !dropped[i.0]);
                }
            }
        }
    }
}

fn app(st: &Store, t: c::Tm) -> Option<(c::Tm, c::Tm)> {
    match st.tm_view(t) {
        View::App { f, a } => Some((f, a)),
        _ => None,
    }
}
fn constant(st: &Store, t: c::Tm, name: &str, levels: &[u32]) -> bool {
    matches!(st.tm_view(t),View::Const{name:n,levels:u} if st.name(n)==name && st.items(u)==levels)
}

impl Fx<'_, '_> {
    // A listed variable is bound to the current contents on every arrival.
    pub(super) fn arrival(
        &mut self,
        index: usize,
        s: &c::Stmt,
        listed: &[c::Listed],
        params: &[(String, c::LogicalTy)],
    ) -> Result<StmtId> {
        self.arrive();
        let mut prefix = vec![];
        for (_, ty) in params {
            self.order(ty, listed, false, &mut prefix);
        }
        self.prefixed(s, prefix).map_err(|e| e.child(index as u32))
    }

    fn term(&self, t: c::Tm, listed: &[c::Listed]) -> Option<(Bound, u32, bool)> {
        let st = self.cx.st;
        if let View::Nat { n } = st.tm_view(t) {
            return Some((Bound::Literal(st.name(n).parse().ok()?), 0, false));
        }
        // PSigma.fst Nat uN.fits variable
        let (projection, var) = app(st, t)?;
        let (fst_nat, fits) = app(st, projection)?;
        let (fst, nat) = app(st, fst_nat)?;
        if !constant(st, fst, "PSigma.fst", &[1, 0]) || !constant(st, nat, "Nat", &[]) {
            return None;
        }
        let View::Var { x } = st.tm_view(var) else {
            return None;
        };
        let name = st.name(x);
        let listed = listed.iter().find(|item| item.var == name);
        if listed.is_none()
            && !self
                .orders
                .sig?
                .params
                .iter()
                .any(|(n, (mode, _))| n == name && *mode == CMode::Val)
        {
            return None;
        }
        let slot = listed.map_or(name, |item| item.place.as_str());
        let Bind::Place(p, Ty::Int { signed: false, .. }) = self.names.get(slot)? else {
            return None;
        };
        let l = p.as_local()?;
        if self.locals[l.0].name != slot {
            return None;
        }
        let bits = match self.types[self.locals[l.0].ty.0] {
            RTy::Int {
                bits,
                signed: false,
            }
            | RTy::Size {
                bits,
                signed: false,
            } => bits,
            _ => return None,
        };
        let expected = match bits {
            8 => "u8.fits",
            16 => "u16.fits",
            32 => "u32.fits",
            64 => "u64.fits",
            _ => return None,
        };
        if !constant(st, fits, expected, &[]) {
            return None;
        }
        // Exclude borrowed parameters, including a listed borrowed slot.
        if self
            .orders
            .sig?
            .params
            .iter()
            .any(|(n, (mode, _))| n == slot && *mode != CMode::Val)
        {
            return None;
        }
        Some((Bound::Local(l), bits, listed.is_none()))
    }

    pub(super) fn order(
        &mut self,
        ty: &c::LogicalTy,
        listed: &[c::Listed],
        entry: bool,
        out: &mut Vec<StmtId>,
    ) {
        let c::LogicalTy::Ty { r#type } = ty else {
            return;
        };
        // Development builds stop here. Nothing there reads a fact, and
        // retaining one would relink its function after a proof-only edit.
        if self.orders.sig.is_none() || self.planning() == super::super::Planning::Reference {
            return;
        }
        self.project(*r#type, listed, entry, out, 4);
    }

    fn project(
        &mut self,
        prop: c::Tm,
        listed: &[c::Listed],
        entry: bool,
        out: &mut Vec<StmtId>,
        depth: u8,
    ) {
        let st = self.cx.st;
        let Some((le_a, b)) = app(st, prop) else {
            return;
        };
        let Some((le, a)) = app(st, le_a) else { return };
        // Bound the traversal even if Core shares a large conjunction DAG.
        if depth > 0 && constant(st, le, "And", &[]) {
            self.project(a, listed, entry, out, depth - 1);
            self.project(b, listed, entry, out, depth - 1);
            return;
        }
        if let Some((eq, nat)) = app(st, le)
            && constant(st, eq, "Eq", &[1])
            && constant(st, nat, "Nat", &[])
        {
            self.relation(a, b, false, listed, entry, out);
            self.relation(b, a, false, listed, entry, out);
            return;
        }
        if !constant(st, le, "Nat.le", &[]) {
            return;
        }
        let (a, strict) = match app(st, a) {
            Some((succ, n)) if constant(st, succ, "Nat.succ", &[]) => (n, true),
            _ => (a, false),
        };
        self.relation(a, b, strict, listed, entry, out);
    }

    fn relation(
        &mut self,
        a: c::Tm,
        b: c::Tm,
        strict: bool,
        listed: &[c::Listed],
        entry: bool,
        out: &mut Vec<StmtId>,
    ) {
        let Some((left, l, x)) = self.term(a, listed) else {
            return;
        };
        let Some((right, r, y)) = self.term(b, listed) else {
            return;
        };
        let bits = l.max(r);
        if bits == 0
            || (l != 0 && r != 0 && l != r)
            || [left, right]
                .iter()
                .any(|v| matches!(v,Bound::Literal(n) if bits<64 && *n>=1u64<<bits))
        {
            return;
        }
        let level = self.planning();
        if entry || level >= super::super::Planning::Semantic {
            if entry || self.path.entry_snapshot || (!x && !y) {
                self.path.add(crate::relations::Order(left, strict, right));
            }
            // Only residual parameter relations have a backend consumer.
            if level >= super::super::Planning::Compact
                && [(left, x), (right, y)]
                    .iter()
                    .any(|(v, input)| matches!(v, Bound::Local(_)) && !input)
            {
                return;
            }
        }
        let id = self.emit(Stmt::Order {
            bits,
            left,
            strict,
            right,
        });
        out.push(id);
        if !entry {
            for (term, input) in [(left, x), (right, y)] {
                if let (Bound::Local(l), true) = (term, input) {
                    self.orders.pending.push((id, l));
                }
            }
        }
    }
}
