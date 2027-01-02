//! Storage for untagged constructors after IR verification. The three
//! emitters use the same decisions without changing the retained IR.
use proverb_erase::*;
use std::collections::HashSet;

#[derive(Default)]
pub struct Plan {
    edits: Vec<Edit>,
    unused: Vec<bool>,
}

enum Edit {
    Keep,
    Omit,
    Empty(LocalId),
    Write(Box<Stmt>),
}

static SKIP: Stmt = Stmt::Block(vec![]);

impl Plan {
    pub fn statement<'a>(&'a self, f: &'a Function, id: StmtId) -> &'a Stmt {
        match self.edits.get(id.0) {
            Some(Edit::Omit | Edit::Empty(_)) => &SKIP,
            Some(Edit::Write(s)) => s,
            _ => &f.statements[id.0],
        }
    }

    /// Whether the statement is emitted as it stands.
    pub fn keeps(&self, id: StmtId) -> bool {
        matches!(self.edits.get(id.0), None | Some(Edit::Keep))
    }

    /// A temporary whose only assignment and only read both disappeared.
    pub fn unused(&self, i: usize) -> bool {
        self.unused.get(i).copied().unwrap_or(false)
    }

    /// An empty local which still flows by value, e.g. into a return.
    pub fn empty_value(&self, id: StmtId) -> Option<LocalId> {
        match self.edits.get(id.0) {
            Some(Edit::Empty(x)) => Some(*x),
            _ => None,
        }
    }

    fn omit(&mut self, id: StmtId) {
        self.edits[id.0] = Edit::Omit;
    }

    pub fn new(p: &Program, f: &Function) -> Self {
        let mut plan = Self::default();
        if !f.statements.iter().any(|s| {
            matches!(s,
            Stmt::Assign(_, Value::Enum(e, ..)) if p.enums[*e].untagged)
        }) {
            return plan;
        }
        plan.edits.resize_with(f.statements.len(), || Edit::Keep);
        plan.unused.resize(f.locals.len(), false);
        let mut reads = observations(f);
        let mut writes = vec![0usize; f.locals.len()];
        for s in &f.statements {
            if let Stmt::Assign(dst, _) = s
                && let Some(x) = dst.as_local()
            {
                writes[x.0] += 1;
            }
        }
        // Replace saves the old value and then moves it into a cleanup
        // temporary. An empty by-value select has no runtime reader.
        // Follow only private, whole-local copies in the same block.
        for s in &f.statements {
            let Stmt::Block(ids) = s else { continue };
            for &id in ids.iter().rev() {
                if let Stmt::Assign(dst, Value::Use(Operand::Read(src))) = &f.statements[id.0]
                    && let Some(x) = dst.as_local()
                    && reads[x.0] == 0
                    && matches!(p.types[f.locals[x.0].ty.0], Type::Enum(e) if p.enums[e].untagged)
                {
                    plan.omit(id);
                    if let Some(y) = src.as_local() {
                        reads[y.0] -= 1;
                    }
                }
            }
        }
        for (i, s) in f.statements.iter().enumerate() {
            if let Stmt::Block(ids) = s {
                plan.block(f, ids, &reads, &writes);
            }
            if let Stmt::Assign(dst, Value::Enum(e, variant, fields)) = s
                && p.enums[*e].untagged
            {
                match fields.as_slice() {
                    [] => plan.omit(StmtId(i)),
                    [o] => {
                        // The verified layout already knows the position
                        // of the field. No tag or padding needs a value.
                        let field = dst.clone().then(Proj::Payload {
                            variant: *variant,
                            field: 0,
                        });
                        plan.edits[i] =
                            Edit::Write(Box::new(Stmt::Assign(field, Value::Use(o.clone()))));
                    }
                    _ => {}
                }
            }
        }
        // C needs to distinguish a whole indeterminate aggregate from
        // storage that is only borrowed or indexed. Reuse the counts.
        reads.fill(0);
        for i in 0..f.statements.len() {
            reads_of(plan.statement(f, StmtId(i)), |q| {
                if let Some(x) = q.as_local() {
                    reads[x.0] += 1;
                }
            });
        }
        for (edit, s) in plan.edits.iter_mut().zip(&f.statements) {
            if matches!(edit, Edit::Omit)
                && let Stmt::Assign(
                    dst,
                    Value::Enum(..) | Value::Array(_) | Value::ArrayRepeat(_) | Value::Use(_),
                ) = s
                && let Some(x) = dst.as_local()
                && reads[x.0] != 0
            {
                *edit = Edit::Empty(x);
            }
        }
        plan
    }

    fn block(&mut self, f: &Function, ids: &[StmtId], reads: &[usize], writes: &[usize]) {
        // Track only uninterrupted runs of empty constructions. In
        // particular stop at every call, indirect write or control edge.
        let mut empty = HashSet::new();
        let mut previous: Option<StmtId> = None;
        for &id in ids {
            if matches!(self.edits[id.0], Edit::Omit) {
                if let Stmt::Assign(dst, Value::Enum(..)) = &f.statements[id.0] {
                    if let Some(x) = dst.as_local() {
                        empty.insert(x);
                    } else {
                        empty.clear();
                    }
                    previous = None;
                }
                continue;
            }
            let s = &f.statements[id.0];
            if let Stmt::Assign(dst, v) = s {
                let known = |o: &Operand| {
                    matches!(o, Operand::Read(src)
                    if src.as_local().is_some_and(|x| empty.contains(&x)))
                };
                let unwritten = match v {
                    Value::ArrayRepeat(o) | Value::Use(o) => known(o),
                    Value::Array(os) => !os.is_empty() && os.iter().all(known),
                    _ => false,
                };
                if unwritten {
                    s.for_each_operand(|o| {
                        if let Operand::Read(q) = o
                            && let Some(x) = q.as_local()
                            && reads[x.0] == 1
                            && writes[x.0] == 1
                        {
                            self.unused[x.0] = true;
                        }
                    });
                    self.omit(id);
                    if let Some(x) = dst.as_local() {
                        empty.insert(x);
                    } else {
                        empty.clear();
                    }
                    previous = None;
                    continue;
                }
                // Forward an immediately preceding payload store into its
                // sole consumer. Reads through aliases count as observations.
                if let Value::Use(Operand::Read(src)) = v
                    && let Some(x) = src.as_local()
                    && reads[x.0] == 1
                    && let Some(prev) = previous
                    && let Edit::Write(write) = &self.edits[prev.0]
                    && let Stmt::Assign(field, value) = &**write
                    && field.root == src.root
                    && field.path.len() == 1
                {
                    let to = dst.clone().then(field.path[0]);
                    let write = Stmt::Assign(to, value.clone());
                    self.omit(prev);
                    self.edits[id.0] = Edit::Write(Box::new(write));
                    self.unused[x.0] = writes[x.0] == 1;
                }
            }
            empty.clear();
            previous = Some(id);
        }
    }
}

/// Visit each place that `s` reads by value. An argument that is moved into a
/// call is one, although it is no operand.
fn reads_of(s: &Stmt, mut visit: impl FnMut(&Place)) {
    s.for_each_operand(|o| {
        if let Operand::Read(q) = o {
            visit(q);
        }
    });
    if let Stmt::Assign(_, Value::Call(_, args) | Value::CallPtr(_, args)) = s {
        for a in args {
            if let Arg::Moved(q) = a {
                visit(q);
            }
        }
    }
}

// A count of zero permits removing a dead copy, one permits forwarding.
// Keep parameters and any local used as a place or by address. Only
// untagged aggregate locals are candidates, never pointers or indices.
fn observations(f: &Function) -> Vec<usize> {
    let mut reads = vec![0; f.locals.len()];
    for a in &f.params {
        reads[a.local.0] = 2;
    }
    for s in &f.statements {
        if let Stmt::Case(_, arms)
        | Stmt::CasePlace(_, arms)
        | Stmt::CaseMove(_, arms)
        | Stmt::CaseShared(_, arms) = s
        {
            for x in arms.iter().flat_map(|arm| &arm.binds) {
                reads[x.0] += 2;
            }
        }
        reads_of(s, |q| {
            if let Root::Local(x) = q.root {
                reads[x.0] += if q.path.is_empty() { 1 } else { 2 };
            }
        });
        let mut keep = |q: &Place| {
            if let Root::Local(x) = q.root {
                reads[x.0] += 2;
            }
        };
        match s {
            Stmt::Assign(dst, v) => {
                if !dst.path.is_empty() {
                    keep(dst);
                }
                match v {
                    Value::Range(q, ..) | Value::Address(q) | Value::Len(q, _) => keep(q),
                    Value::Call(_, args) | Value::CallPtr(_, args) => {
                        for a in args {
                            if let Arg::Mutable(q) | Arg::Shared(q) = a {
                                keep(q);
                            }
                        }
                    }
                    _ => {}
                }
            }
            Stmt::CasePlace(q, _) | Stmt::CaseMove(q, _) | Stmt::CaseShared(q, _) => keep(q),
            Stmt::Atomic { at, old, .. } => {
                keep(at);
                if let Some(q) = old {
                    keep(q);
                }
            }
            Stmt::CompareExchange { at, done, old, .. } => {
                keep(at);
                keep(done);
                keep(old);
            }
            _ => {}
        }
    }
    reads
}
