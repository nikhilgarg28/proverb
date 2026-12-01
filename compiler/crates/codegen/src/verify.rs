use super::*;
use std::collections::{HashMap, HashSet};

/// Check runtime types, IDs and structured control flow. This deliberately does
/// not re-prove ownership, initialization, contracts or pointer validity: only
/// checked core may be erased. An error here is a compiler invariant failure.
pub fn verify(p: &Program, threads: usize) -> Result<()> {
    verify_program(p, threads).map_err(|e| format!("invalid runtime IR: {e}"))
}
fn verify_program(p: &Program, threads: usize) -> Result<()> {
    let mut types = HashMap::with_capacity(p.types.len());
    for (i, t) in p.types.iter().enumerate() {
        if types.insert(t, TypeId(i)).is_some() {
            return Err(format!("type {i}: duplicate interned type"));
        }
        match t {
            Type::Pointer(t) if t.0 >= i => {
                return Err(format!("type {i}: pointee must precede its pointer type"));
            }
            Type::Struct(s) if *s >= p.structs.len() => {
                return Err(format!("type {i}: unknown struct {s}"));
            }
            Type::Enum(e) if *e >= p.enums.len() => {
                return Err(format!("type {i}: unknown enum {e}"));
            }
            _ => (),
        }
    }
    let valid_ty = |t: TypeId| -> Result<()> {
        if t.0 >= p.types.len() {
            Err(format!("unknown type {}", t.0))
        } else {
            Ok(())
        }
    };
    for t in [Type::U32, Type::Bool, Type::Unit] {
        if !types.contains_key(&t) {
            return Err(format!("missing primitive type {t:?}"));
        }
    }
    for (s, d) in p.structs.iter().enumerate() {
        if !types.contains_key(&Type::Struct(s)) {
            return Err(format!("{}: missing struct type", d.name));
        }
        for f in &d.fields {
            valid_ty(f.ty)?;
        }
    }
    for (e, d) in p.enums.iter().enumerate() {
        if !types.contains_key(&Type::Enum(e)) {
            return Err(format!("{}: missing enum type", d.name));
        }
        if d.variants.len() > u32::MAX as usize {
            return Err(format!("{}: enum tag exceeds u32", d.name));
        }
        for v in &d.variants {
            for &t in &v.fields {
                valid_ty(t)?;
            }
        }
    }
    for (_, t) in &p.type_exports {
        if let Some(t) = t {
            valid_ty(*t)?;
        }
    }
    // By-value dependencies must be acyclic; pointers break layout recursion.
    // Use an explicit stack so malformed input cannot overflow the verifier's stack.
    let mut state = vec![0; p.types.len()];
    for root in 0..p.types.len() {
        let mut work = vec![(TypeId(root), false)];
        while let Some((t, exit)) = work.pop() {
            if exit {
                state[t.0] = 2;
                continue;
            }
            match state[t.0] {
                2 => continue,
                1 => {
                    return Err(format!(
                        "type {}: recursive aggregate has no finite layout",
                        t.0
                    ));
                }
                _ => (),
            }
            state[t.0] = 1;
            work.push((t, true));
            match p.types[t.0] {
                Type::Struct(s) => work.extend(p.structs[s].fields.iter().map(|f| (f.ty, false))),
                Type::Enum(e) => work.extend(
                    p.enums[e]
                        .variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .map(|t| (*t, false)),
                ),
                _ => (),
            }
        }
    }
    // Validate every declaration first: calls can refer forward to any function.
    for f in &p.functions {
        valid_ty(f.result)?;
        for l in &f.locals {
            valid_ty(l.ty)?;
        }
        let mut params = HashSet::new();
        for a in &f.params {
            if a.local.0 >= f.locals.len() {
                return Err(format!("{}: parameter has unknown local", f.name));
            }
            if !params.insert(a.local) {
                return Err(format!("{}: duplicate parameter local", f.name));
            }
        }
        if f.body.is_none()
            && f.statements
                .iter()
                .any(|s| !matches!(s, Stmt::Block(ss) if ss.is_empty()))
        {
            return Err(format!(
                "{}: declaration has statements without a body",
                f.name
            ));
        }
    }
    for result in map_items(p.functions.len(), threads, |id| {
        let f = &p.functions[id];
        Verify {
            p,
            f,
            types: &types,
        }
        .body()
        .map_err(|e| format!("{}: {e}", f.name))
    }) {
        result?;
    }
    Ok(())
}
struct Verify<'a> {
    p: &'a Program,
    f: &'a Function,
    types: &'a HashMap<&'a Type, TypeId>,
}
impl Verify<'_> {
    fn ty(&self, t: Type) -> Result<TypeId> {
        self.types
            .get(&t)
            .copied()
            .ok_or_else(|| format!("missing type {t:?}"))
    }
    fn local(&self, l: LocalId) -> Result<TypeId> {
        self.f
            .locals
            .get(l.0)
            .map(|l| l.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }
    fn place(&self, p: Place) -> Result<TypeId> {
        match p {
            Place::Local(l) => self.local(l),
            Place::Field(l, field) => {
                let Type::Struct(s) = self.p.types[self.local(l)?.0] else {
                    return Err("field projection on a non-struct".into());
                };
                self.p.structs[s]
                    .fields
                    .get(field)
                    .map(|f| f.ty)
                    .ok_or_else(|| format!("unknown field {field}"))
            }
        }
    }
    fn operand(&self, o: Operand) -> Result<TypeId> {
        match o {
            Operand::Read(p) => self.place(p),
            Operand::U32(_) => self.ty(Type::U32),
            Operand::Bool(_) => self.ty(Type::Bool),
            Operand::Unit => self.ty(Type::Unit),
        }
    }
    fn expect(&self, actual: TypeId, expected: TypeId) -> Result<()> {
        if actual == expected {
            Ok(())
        } else {
            Err(format!(
                "type mismatch: {:?}, expected {:?}",
                self.p.types[actual.0], self.p.types[expected.0]
            ))
        }
    }
    fn operands(&self, values: &[Operand], types: impl IntoIterator<Item = TypeId>) -> Result<()> {
        let mut types = types.into_iter();
        for &v in values {
            let t = types.next().ok_or("too many aggregate fields")?;
            self.expect(self.operand(v)?, t)?;
        }
        if types.next().is_some() {
            return Err("missing aggregate fields".into());
        }
        Ok(())
    }
    fn pointee(&self, l: LocalId) -> Result<TypeId> {
        match self.p.types[self.local(l)?.0] {
            Type::Pointer(t) => Ok(t),
            _ => Err("load or store requires a pointer".into()),
        }
    }
    fn value(&self, v: &Value) -> Result<TypeId> {
        match v {
            Value::Use(o) => self.operand(*o),
            Value::Prim(op, a, b) => {
                let u = self.ty(Type::U32)?;
                let a = self.operand(*a)?;
                self.expect(self.operand(*b)?, a)?;
                if !matches!(op, Op::Eq) || self.p.types[a.0] != Type::Bool {
                    self.expect(a, u)?;
                }
                self.ty(if matches!(op, Op::Eq | Op::Lt | Op::Ne) {
                    Type::Bool
                } else {
                    Type::U32
                })
            }
            Value::Call(id, args) => {
                let f = self
                    .p
                    .functions
                    .get(*id)
                    .ok_or_else(|| format!("unknown function {id}"))?;
                if args.len() != f.params.len() {
                    return Err("call argument count differs from signature".into());
                }
                for (arg, param) in args.iter().zip(&f.params) {
                    let (mode, ty) = match arg {
                        Arg::Value(o) => (Mode::Value, self.operand(*o)?),
                        Arg::Shared(p) => (Mode::Shared, self.place(*p)?),
                        Arg::Mutable(p) => (Mode::Mutable, self.place(*p)?),
                    };
                    if mode != param.mode {
                        return Err("call argument mode differs from signature".into());
                    }
                    self.expect(ty, f.locals[param.local.0].ty)?;
                }
                Ok(f.result)
            }
            Value::Struct(id, fields) => {
                let d = self
                    .p
                    .structs
                    .get(*id)
                    .ok_or_else(|| format!("unknown struct {id}"))?;
                self.operands(fields, d.fields.iter().map(|f| f.ty))?;
                self.ty(Type::Struct(*id))
            }
            Value::Enum(id, variant, fields) => {
                let d = self
                    .p
                    .enums
                    .get(*id)
                    .ok_or_else(|| format!("unknown enum {id}"))?;
                let v = d
                    .variants
                    .get(*variant)
                    .ok_or_else(|| format!("unknown variant {variant}"))?;
                self.operands(fields, v.fields.iter().copied())?;
                self.ty(Type::Enum(*id))
            }
            Value::Address(p) => self.ty(Type::Pointer(self.place(*p)?)),
            Value::Load(l) => self.pointee(*l),
        }
    }
    fn body(&self) -> Result<()> {
        let Some(root) = self.f.body else {
            return Ok(());
        };
        if root.0 >= self.f.statements.len() {
            return Err("unknown body statement".into());
        }
        let mut seen = vec![false; self.f.statements.len()];
        let mut labels = HashSet::new();
        let mut active = HashSet::new();
        let mut work = vec![(root, None)];
        while let Some((id, exit_loop)) = work.pop() {
            if let Some(label) = exit_loop {
                active.remove(&label);
                continue;
            }
            let s = &self.f.statements[id.0];
            // The shared empty block is the eraser's no-op sentinel.
            if matches!(s, Stmt::Block(ss) if ss.is_empty()) {
                seen[id.0] = true;
                continue;
            }
            if seen[id.0] {
                return Err(format!(
                    "statement {}: nonempty statement has multiple parents",
                    id.0
                ));
            }
            seen[id.0] = true;
            let checked = (|| -> Result<()> {
                let mut child = |c: StmtId| -> Result<()> {
                    if c.0 >= id.0 {
                        return Err("child statement must precede its parent".into());
                    }
                    work.push((c, None));
                    Ok(())
                };
                match s {
                    Stmt::Block(ss) => {
                        for &s in ss.iter().rev() {
                            child(s)?;
                        }
                    }
                    Stmt::Assign(p, v) => self.expect(self.value(v)?, self.place(*p)?)?,
                    Stmt::If(o, a, b) => {
                        self.expect(self.operand(*o)?, self.ty(Type::Bool)?)?;
                        child(*b)?;
                        child(*a)?;
                    }
                    Stmt::Case(o, arms) => {
                        let Type::Enum(e) = self.p.types[self.operand(*o)?.0] else {
                            return Err("case requires an enum".into());
                        };
                        let variants = &self.p.enums[e].variants;
                        let mut matched = vec![false; variants.len()];
                        for arm in arms {
                            let v = variants.get(arm.variant).ok_or("unknown case variant")?;
                            if matched[arm.variant] {
                                return Err("duplicate case variant".into());
                            }
                            matched[arm.variant] = true;
                            if arm.binds.len() != v.fields.len() {
                                return Err("case binding count differs from variant".into());
                            }
                            let mut binds = HashSet::new();
                            for (&l, &t) in arm.binds.iter().zip(&v.fields) {
                                if !binds.insert(l) {
                                    return Err("duplicate case binding".into());
                                }
                                self.expect(self.local(l)?, t)?;
                            }
                            child(arm.body)?;
                        }
                        if matched.contains(&false) {
                            return Err("case is not exhaustive".into());
                        }
                    }
                    Stmt::Loop(label, body) => {
                        if *label >= self.f.statements.len() {
                            return Err("loop label exceeds the function arena".into());
                        }
                        if !labels.insert(*label) {
                            return Err("duplicate loop label".into());
                        }
                        active.insert(*label);
                        // Exit events must follow the whole body.
                        if body.0 >= id.0 {
                            return Err("child statement must precede its parent".into());
                        }
                        work.push((id, Some(*label)));
                        work.push((*body, None));
                    }
                    Stmt::Break(label) | Stmt::Continue(label) => {
                        if !active.contains(label) {
                            return Err("loop label is not in scope".into());
                        }
                    }
                    Stmt::Return(o) => self.expect(self.operand(*o)?, self.f.result)?,
                    Stmt::Abort => (),
                    Stmt::End(l) => {
                        self.local(*l)?;
                    }
                    Stmt::Assert(o) => self.expect(self.operand(*o)?, self.ty(Type::Bool)?)?,
                    Stmt::Store(l, o) => self.expect(self.operand(*o)?, self.pointee(*l)?)?,
                }
                Ok(())
            })();
            checked.map_err(|e| format!("statement {}: {e}", id.0))?;
        }
        for (i, visited) in seen.iter().enumerate() {
            if !visited && !matches!(&self.f.statements[i], Stmt::Block(ss) if ss.is_empty()) {
                return Err(format!("statement {i}: unreachable arena entry"));
            }
        }
        Ok(())
    }
}
