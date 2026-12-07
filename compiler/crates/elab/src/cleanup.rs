//! Make implicit Discard explicit before core checking. Ownership state is
//! compile-time only. Branches use a journal; no runtime move flags are added.
use c::generics::{
    environment::{Environment, Scope},
    substitute::Substitution,
};
use proverb_core as c;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Eq)]
enum Value {
    Empty,
    Whole,
    Opened {
        missing: BTreeSet<String>,
        destructed: bool,
    },
}
struct Slot {
    name: String,
    ty: c::Ty,
    owned: bool,
}
struct Loop {
    name: String,
    mark: usize,
    exits: Vec<BTreeMap<usize, Value>>,
}
struct Cleanup<'p> {
    env: Environment<'p>,
    scope: Scope,
    slots: Vec<Slot>,
    ids: BTreeMap<String, usize>,
    values: Vec<Value>,
    journal: Vec<(usize, Value)>,
    serial: usize,
    loops: Vec<Loop>,
}
// A tail conditional returns on each path. Put the final return on those
// edges before inserting scope-exit cleanup. Never move cleanup across a
// continuing join or any observable statement.
fn tail_returns(s: &c::Stmt) -> c::Stmt {
    match s {
        c::Stmt::Block(ss) => {
            let mut flat = vec![];
            for s in ss {
                match tail_returns(s) {
                    c::Stmt::Block(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            if matches!(flat.last(), Some(c::Stmt::Ret(..))) {
                let mut split = flat.len() - 1;
                while split > 0 && matches!(flat[split - 1], c::Stmt::End(_) | c::Stmt::Skip) {
                    split -= 1;
                }
                if split > 0
                    && matches!(
                        flat[split - 1],
                        c::Stmt::Ite(..) | c::Stmt::CaseE(..) | c::Stmt::CasePlace(..)
                    )
                {
                    let suffix = flat.split_off(split);
                    let branch = flat.pop().unwrap();
                    let append = |body: c::Stmt| {
                        let mut ss = match body {
                            c::Stmt::Block(ss) => ss,
                            other => vec![other],
                        };
                        ss.extend(suffix.clone());
                        tail_returns(&c::Stmt::Block(ss))
                    };
                    let append_arms = |arms: Vec<c::Arm>| {
                        arms.into_iter()
                            .map(|a| c::Arm {
                                body: append(a.body),
                                ..a
                            })
                            .collect()
                    };
                    flat.push(match branch {
                        c::Stmt::Ite(o, a, b) => {
                            c::Stmt::Ite(o, Box::new(append(*a)), Box::new(append(*b)))
                        }
                        c::Stmt::CaseE(o, arms) => c::Stmt::CaseE(o, append_arms(arms)),
                        c::Stmt::CasePlace(m, p, arms) => {
                            c::Stmt::CasePlace(m, p, append_arms(arms))
                        }
                        _ => unreachable!(),
                    });
                }
            }
            c::Stmt::Block(flat)
        }
        c::Stmt::Ite(o, a, b) => c::Stmt::Ite(
            o.clone(),
            Box::new(tail_returns(a)),
            Box::new(tail_returns(b)),
        ),
        c::Stmt::CaseE(o, arms) => c::Stmt::CaseE(o.clone(), tail_arms(arms)),
        c::Stmt::CasePlace(m, p, arms) => c::Stmt::CasePlace(*m, p.clone(), tail_arms(arms)),
        c::Stmt::Loop(n, b) => c::Stmt::Loop(n.clone(), Box::new(tail_returns(b))),
        c::Stmt::ExistOpen(t, names, x, src, b) => c::Stmt::ExistOpen(
            t.clone(),
            names.clone(),
            x.clone(),
            src.clone(),
            Box::new(tail_returns(b)),
        ),
        c::Stmt::ExistOpenAt(t, names, x, m, p, b) => c::Stmt::ExistOpenAt(
            t.clone(),
            names.clone(),
            x.clone(),
            *m,
            p.clone(),
            Box::new(tail_returns(b)),
        ),
        _ => s.clone(),
    }
}
fn tail_arms(arms: &[c::Arm]) -> Vec<c::Arm> {
    arms.iter()
        .map(|a| c::Arm {
            variant: a.variant.clone(),
            binds: a.binds.clone(),
            body: tail_returns(&a.body),
        })
        .collect()
}
impl Cleanup<'_> {
    fn add(&mut self, name: String, ty: c::Ty, owned: bool, value: Value) -> usize {
        if let Some(i) = self.ids.get(&name) {
            return *i;
        }
        let i = self.slots.len();
        self.ids.insert(name.clone(), i);
        self.slots.push(Slot { name, ty, owned });
        self.values.push(value);
        i
    }
    fn set(&mut self, i: usize, v: Value) {
        if self.values[i] != v {
            self.journal.push((i, self.values[i].clone()));
            self.values[i] = v;
        }
    }
    fn rollback(&mut self, mark: usize) -> BTreeMap<usize, Value> {
        let mut changes = BTreeMap::new();
        while self.journal.len() > mark {
            let (i, old) = self.journal.pop().unwrap();
            changes.entry(i).or_insert_with(|| self.values[i].clone());
            self.values[i] = old;
        }
        changes
    }
    fn operand(&mut self, o: &c::Operand) {
        if let c::Operand::Move(p) = o {
            self.consume(p);
        }
    }
    fn consume(&mut self, p: &c::Place) {
        let Some(&i) = self.ids.get(p.root()) else {
            return;
        };
        if !self.slots[i].owned {
            return;
        }
        match p {
            c::Place::Loc(_) => self.set(i, Value::Empty),
            c::Place::Field(_, field) => {
                let (mut missing, destructed) = match &self.values[i] {
                    Value::Whole => (BTreeSet::new(), false),
                    Value::Opened {
                        missing,
                        destructed,
                    } => (missing.clone(), *destructed),
                    Value::Empty => return,
                };
                missing.insert(field.clone());
                self.set(
                    i,
                    Value::Opened {
                        missing,
                        destructed,
                    },
                );
            }
            _ => {}
        }
    }
    fn rval(&mut self, r: &c::RVal) {
        match r {
            c::RVal::Use(o) | c::RVal::ArrayRepeat(o, _) | c::RVal::Unary(_, o) => self.operand(o),
            c::RVal::Prim(_, a, b) => {
                self.operand(a);
                self.operand(b);
            }
            c::RVal::Call(_, args, _, _)
            | c::RVal::Instance(_, args, _, _)
            | c::RVal::CallPtr(_, args) => {
                if let c::RVal::CallPtr(o, _) = r {
                    self.operand(o);
                }
                for a in args {
                    if let c::Arg::Val(o) = a {
                        self.operand(o);
                    }
                }
            }
            c::RVal::Struct(_, fs) | c::RVal::Construct(_, fs) => {
                for (_, o) in fs {
                    self.operand(o);
                }
            }
            c::RVal::Enum(_, _, os) | c::RVal::Variant(_, _, os) | c::RVal::Array(os) => {
                for o in os {
                    self.operand(o);
                }
            }
            _ => {}
        }
    }
    fn fields(&mut self, ty: &c::Ty) -> Option<Vec<(String, c::Ty)>> {
        match self.env.normalize(&self.scope, ty).ok()? {
            c::Ty::Named(n) | c::Ty::Indexed(n, _) => {
                Some(self.env.program.struct_(&n)?.fields.clone())
            }
            c::Ty::Apply(n, ts, is) => {
                let d = self
                    .env
                    .program
                    .generics
                    .structs
                    .iter()
                    .find(|d| d.definition.name == n)?;
                let subst = Substitution {
                    types: d
                        .parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(ts)
                        .collect(),
                    indices: d.indices.iter().cloned().zip(is).collect(),
                };
                Some(
                    d.definition
                        .fields
                        .iter()
                        .map(|(n, t)| (n.clone(), subst.ty(t)))
                        .collect(),
                )
            }
            _ => None,
        }
    }
    fn operand_ty(&mut self, o: &c::Operand) -> Option<c::Ty> {
        let p = match o {
            c::Operand::Copy(p) | c::Operand::Move(p) => p,
            c::Operand::Bool(_) => return Some(c::Ty::Bool),
            _ => return None,
        };
        self.place_type(p)
    }
    fn place_type(&mut self, p: &c::Place) -> Option<c::Ty> {
        let i = *self.ids.get(p.root())?;
        let ty = self.slots[i].ty.clone();
        match p {
            c::Place::Loc(_) => Some(ty),
            c::Place::Field(_, k) => self
                .fields(&ty)?
                .into_iter()
                .find(|(n, _)| n == k)
                .map(|(_, t)| t),
            _ => None,
        }
    }
    fn variants(&mut self, ty: &c::Ty) -> Option<Vec<(String, Vec<c::Ty>)>> {
        match self.env.normalize(&self.scope, ty).ok()? {
            c::Ty::Bool => Some(vec![("true".into(), vec![]), ("false".into(), vec![])]),
            c::Ty::Named(n) => Some(self.env.program.enum_(&n)?.variants.clone()),
            c::Ty::Apply(n, ts, is) => {
                let d = self
                    .env
                    .program
                    .generics
                    .enums
                    .iter()
                    .find(|d| d.definition.name == n)?;
                let subst = Substitution {
                    types: d
                        .parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(ts)
                        .collect(),
                    indices: d.indices.iter().cloned().zip(is).collect(),
                };
                Some(
                    d.definition
                        .variants
                        .iter()
                        .map(|(n, ts)| (n.clone(), ts.iter().map(|t| subst.ty(t)).collect()))
                        .collect(),
                )
            }
            _ => None,
        }
    }
    fn merge(&mut self, exits: &[BTreeMap<usize, Value>]) {
        let touched: BTreeSet<_> = exits.iter().flat_map(|c| c.keys()).copied().collect();
        for i in touched {
            let Some(first) = exits.first() else { break };
            let value = first.get(&i).unwrap_or(&self.values[i]).clone();
            // Core independently rejects nonplain disagreements. Do not
            // repair a continuing join by introducing early destruction.
            let value = if exits
                .iter()
                .all(|e| e.get(&i).unwrap_or(&self.values[i]) == &value)
            {
                value
            } else {
                Value::Empty
            };
            self.set(i, value);
        }
    }
    fn drops(&mut self, i: usize, value: &Value, include_plain: bool) -> Vec<c::Stmt> {
        let slot = &self.slots[i];
        if !slot.owned {
            return vec![];
        }
        let (name, ty) = (slot.name.clone(), slot.ty.clone());
        let class = self.env.classes(&self.scope, &ty);
        let Ok(class) = class else {
            return vec![];
        };
        if (!class.discard
            && !matches!(
                value,
                Value::Opened {
                    destructed: true,
                    ..
                }
            ))
            // a trait value is never plain to the checker (core.check):
            // its content is dropped explicitly, as a type parameter's is
            || (!include_plain && class.plain && !matches!(ty, c::Ty::Exist(..)))
        {
            return vec![];
        }
        match value {
            Value::Empty => vec![],
            Value::Whole => vec![c::Stmt::Drop(c::Place::Loc(name))],
            Value::Opened { missing, .. } => {
                let Some(fields) = self.fields(&ty) else {
                    return vec![];
                };
                let mut out = vec![];
                for (field, ty) in fields {
                    if missing.contains(&field) {
                        continue;
                    }
                    if !self.env.classes(&self.scope, &ty).is_ok_and(|c| c.discard) {
                        return vec![];
                    }
                    out.push(c::Stmt::Drop(c::Place::Field(name.clone(), field)));
                }
                out
            }
        }
    }
    fn statement(&mut self, s: &c::Stmt, ret: &c::Ty) -> (c::Stmt, bool) {
        match s {
            c::Stmt::Block(ss) => {
                let mut out = vec![];
                let mut reaches = true;
                for s in ss {
                    if !reaches {
                        out.push(s.clone());
                        continue;
                    }
                    let (s, r) = self.statement(s, ret);
                    out.push(s);
                    reaches = r;
                }
                (c::Stmt::Block(out), reaches)
            }
            c::Stmt::Var(n, t) => {
                self.add(n.clone(), t.clone(), true, Value::Empty);
                (s.clone(), true)
            }
            c::Stmt::Assign(p, r) => {
                self.rval(r);
                if let Some(&i) = self.ids.get(p.root()) {
                    match p {
                        c::Place::Loc(_) => self.set(i, Value::Whole),
                        c::Place::Field(_, field) => {
                            if let Value::Opened {
                                missing,
                                destructed,
                            } = &self.values[i]
                            {
                                let mut missing = missing.clone();
                                missing.remove(field);
                                self.set(
                                    i,
                                    Value::Opened {
                                        missing,
                                        destructed: *destructed,
                                    },
                                );
                            }
                        }
                        _ => {}
                    }
                }
                (s.clone(), true)
            }
            c::Stmt::End(n) => {
                let mut out = vec![];
                if let Some(&i) = self.ids.get(n) {
                    out = self.drops(i, &self.values[i].clone(), false);
                    self.set(i, Value::Empty);
                }
                out.push(s.clone());
                (c::Stmt::Block(out), true)
            }
            c::Stmt::Drop(p) => {
                self.consume(p);
                (s.clone(), true)
            }
            c::Stmt::Unpack(n) | c::Stmt::Destruct(n) => {
                if let Some(&i) = self.ids.get(n) {
                    let missing = match &self.values[i] {
                        Value::Opened { missing, .. } => missing.clone(),
                        _ => BTreeSet::new(),
                    };
                    self.set(
                        i,
                        Value::Opened {
                            missing,
                            destructed: matches!(s, c::Stmt::Destruct(_)),
                        },
                    );
                }
                (s.clone(), true)
            }
            c::Stmt::Pack(n) => {
                if let Some(&i) = self.ids.get(n) {
                    self.set(i, Value::Whole);
                }
                (s.clone(), true)
            }
            c::Stmt::Ret(o, gs) => {
                self.operand(o);
                let mut drops = vec![];
                for i in (0..self.slots.len()).rev() {
                    drops.extend(self.drops(i, &self.values[i].clone(), false));
                }
                if drops.is_empty() {
                    return (s.clone(), false);
                }
                let name = loop {
                    let n = format!("$return {}", self.serial);
                    self.serial += 1;
                    if !self.ids.contains_key(&n) {
                        break n;
                    }
                };
                let mut out = vec![
                    c::Stmt::Var(name.clone(), ret.clone()),
                    c::Stmt::Assign(c::Place::Loc(name.clone()), c::RVal::Use(o.clone())),
                ];
                out.extend(drops);
                out.push(c::Stmt::Ret(
                    c::Operand::Move(c::Place::Loc(name)),
                    gs.clone(),
                ));
                (c::Stmt::Block(out), false)
            }
            c::Stmt::Ite(o, a, b) => {
                self.operand(o);
                let mark = self.journal.len();
                let (a, ar) = self.statement(a, ret);
                let ac = self.rollback(mark);
                let (b, br) = self.statement(b, ret);
                let bc = self.rollback(mark);
                let touched: BTreeSet<_> = ac.keys().chain(bc.keys()).copied().collect();
                for i in touched {
                    let av = ac.get(&i).unwrap_or(&self.values[i]).clone();
                    let bv = bc.get(&i).unwrap_or(&self.values[i]).clone();
                    let value = match (ar, br) {
                        (true, true) if av != bv => {
                            // A nonplain disagreement is rejected by core.
                            // Cleanup is allowed only on actual scope exits.
                            Value::Empty
                        }
                        (true, _) => av,
                        (_, true) => bv,
                        _ => self.values[i].clone(),
                    };
                    self.set(i, value);
                }
                (c::Stmt::Ite(o.clone(), Box::new(a), Box::new(b)), ar || br)
            }
            c::Stmt::CaseE(_, arms) | c::Stmt::CasePlace(_, _, arms) => {
                let ty = match s {
                    c::Stmt::CaseE(o, _) => self.operand_ty(o),
                    c::Stmt::CasePlace(_, place, _) => self.place_type(place),
                    _ => unreachable!(),
                };
                let variants = ty.and_then(|t| self.variants(&t));
                let Some(variants) = variants else {
                    return (s.clone(), true);
                };
                if let c::Stmt::CaseE(o, _) = s {
                    self.operand(o);
                }
                let mark = self.journal.len();
                let mut out = vec![];
                let mut exits = vec![];
                for arm in arms {
                    if let c::Stmt::CasePlace(c::CaseAccess::MoveBound, place, _) = s
                        && !arm.binds.is_empty()
                    {
                        self.consume(place);
                    }
                    let Some((_, payload)) = variants.iter().find(|(n, _)| n == &arm.variant)
                    else {
                        return (s.clone(), true);
                    };
                    for (n, t) in arm.binds.iter().zip(payload) {
                        let i = self.add(n.clone(), t.clone(), true, Value::Empty);
                        self.set(i, Value::Whole);
                    }
                    let (body, reaches) = self.statement(&arm.body, ret);
                    let state = self.rollback(mark);
                    if reaches {
                        exits.push(state);
                    }
                    out.push(c::Arm {
                        body,
                        ..arm.clone()
                    });
                }
                self.merge(&exits);
                let case = match s {
                    c::Stmt::CaseE(o, _) => c::Stmt::CaseE(o.clone(), out),
                    c::Stmt::CasePlace(m, p, _) => c::Stmt::CasePlace(*m, p.clone(), out),
                    _ => unreachable!(),
                };
                (case, !exits.is_empty())
            }
            c::Stmt::Loop(n, b) => {
                let mark = self.journal.len();
                self.loops.push(Loop {
                    name: n.clone(),
                    mark,
                    exits: vec![],
                });
                let (b, _) = self.statement(b, ret);
                let exits = self.loops.pop().unwrap().exits;
                self.rollback(mark);
                self.merge(&exits);
                (c::Stmt::Loop(n.clone(), Box::new(b)), !exits.is_empty())
            }
            c::Stmt::ExistOpen(t, names, x, src, b) => {
                // The content's type mentions the destructured types, which
                // this scope does not know: its value is not tracked.
                self.operand(src);
                let (b, reaches) = self.statement(b, ret);
                (
                    c::Stmt::ExistOpen(t.clone(), names.clone(), x.clone(), src.clone(), Box::new(b)),
                    reaches,
                )
            }
            c::Stmt::ExistOpenAt(t, names, x, m, p, b) => {
                let (b, reaches) = self.statement(b, ret);
                (
                    c::Stmt::ExistOpenAt(t.clone(), names.clone(), x.clone(), *m, p.clone(), Box::new(b)),
                    reaches,
                )
            }
            c::Stmt::Brk(n) => {
                if let Some(l) = self.loops.iter_mut().rev().find(|l| &l.name == n) {
                    let mut state = BTreeMap::new();
                    for (i, _) in &self.journal[l.mark..] {
                        state.insert(*i, self.values[*i].clone());
                    }
                    l.exits.push(state);
                }
                (s.clone(), false)
            }
            c::Stmt::Cont(_) | c::Stmt::EliminateFalse | c::Stmt::Abort => (s.clone(), false),
            _ => (s.clone(), true),
        }
    }
}

pub(crate) fn function(program: &c::Program, generic: &c::GenericFnDecl) -> c::FnDecl {
    in_scope(
        program,
        generic,
        Scope {
            parameters: generic.parameters.clone(),
            bounds: generic.bounds.clone(),
            equalities: generic.equalities.clone(),
            ..Default::default()
        },
    )
}
pub(crate) fn in_scope(
    program: &c::Program,
    generic: &c::GenericFnDecl,
    scope: Scope,
) -> c::FnDecl {
    let mut f = generic.definition.clone();
    let Some(body) = &f.body else { return f };
    let mut cleanup = Cleanup {
        env: Environment::new(program),
        scope,
        slots: vec![],
        ids: BTreeMap::new(),
        values: vec![],
        journal: vec![],
        serial: 0,
        loops: vec![],
    };
    for p in &f.params {
        cleanup.add(
            p.name.clone(),
            p.ty.clone(),
            p.mode == c::Mode::Val,
            Value::Whole,
        );
    }
    f.body = Some(cleanup.statement(&tail_returns(body), &f.ret).0);
    f
}
