//! Prove that a private, verified function returns its sole input in
//! place. This does not grant a source-level conversion. It recognizes
//! an existing checked conversion by following its actual computations.
//! Every output component must originate at the corresponding input
//! path, with the same offset. No other computations may be discarded.
use crate::native_layout::Layout;
use proverb_erase::*;

#[derive(Default)]
pub struct Forward {
    // None = not examined. Mark a function false before descending into
    // callees so a recursive call cannot justify its own removal.
    functions: Vec<Option<bool>>,
    /// For each union, the only nonempty variant if it consists of
    /// a single field occupying the entire representation.
    payloads: Vec<Option<usize>>,
}

/// Inline storage only. A slice element or a pointer's pointee lives
/// outside the local whose writes we can account for.
fn inline_path(p: &Program, mut ty: TypeId, path: &[Proj]) -> bool {
    for &step in path {
        match step {
            Proj::Field(_) | Proj::Payload { .. } => (),
            Proj::Element(Index::Literal(_)) if matches!(p.types[ty.0], Type::Array(..)) => (),
            _ => return false,
        }
        let Some(next) = p.project(ty, step) else {
            return false;
        };
        ty = next;
    }
    true
}

impl Forward {
    /// True when whole-program release analysis ran on this program.
    pub fn enabled(&self) -> bool {
        !self.functions.is_empty()
    }

    pub fn analyze(p: &Program, layouts: &[Layout]) -> Self {
        let mut payloads = vec![None; p.enums.len()];
        for (ty, l) in p.types.iter().zip(layouts) {
            let Type::Enum(e) = *ty else { continue };
            let decl = &p.enums[e];
            if !decl.untagged {
                continue;
            }
            let mut variants = decl
                .variants
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.fields.is_empty());
            if let Some((index, v)) = variants.next()
                && variants.next().is_none()
                && let [t] = v.fields.as_slice()
                && l.variants[index] == [0]
                && (l.size, l.align) == (layouts[t.0].size, layouts[t.0].align)
            {
                payloads[e] = Some(index);
            }
        }
        let mut out = Self {
            payloads,
            functions: vec![None; p.functions.len()],
        };
        for id in 0..p.functions.len() {
            out.check(p, layouts, id, 0);
        }
        out
    }

    pub fn input<'a>(&self, v: &'a Value) -> Option<&'a Operand> {
        if let Value::SlotArray(o) = v {
            return Some(o);
        }
        if let Value::Enum(e, variant, fields) = v
            && self.payloads.get(*e) == Some(&Some(*variant))
            && let [input] = fields.as_slice()
        {
            return Some(input);
        }
        if let Value::Call(id, args) = v
            && self.functions.get(*id) == Some(&Some(true))
            && let [Arg::Value(o)] = args.as_slice()
        {
            Some(o)
        } else {
            None
        }
    }

    /// Substitute a borrowed argument for the root of a verified accessor
    /// that only returns a field address. Limit this to fixed projections:
    /// no callee locals, dereferences or dynamic index computations can
    /// escape. A separately cached partition cannot see the callee body.
    pub fn borrowed_place(&self, f: &Function, args: &[Arg]) -> Option<Place> {
        if self.functions.is_empty() || !f.linkage.is_internal() {
            return None;
        }
        let [param] = f.params.as_slice() else {
            return None;
        };
        let input = match (param.mode, args) {
            (Mode::Shared, [Arg::Shared(p)]) | (Mode::Mutable, [Arg::Mutable(p)]) => p,
            _ => return None,
        };
        let Stmt::Block(body) = &f.statements[f.body?.0] else {
            return None;
        };
        let [bind, ret] = body.as_slice() else {
            return None;
        };
        let Stmt::Assign(tmp, Value::Address(place)) = &f.statements[bind.0] else {
            return None;
        };
        if tmp.as_local()? == param.local
            || !matches!(&f.statements[ret.0], Stmt::Return(Operand::Read(p)) if p == tmp)
            || place.root != Root::Local(param.local)
            || !place
                .path
                .iter()
                .all(|p| matches!(p, Proj::Field(_) | Proj::Payload { .. }))
        {
            return None;
        }
        let mut projected = input.clone();
        projected.path.extend_from_slice(&place.path);
        Some(projected)
    }

    /// Whole-slot aliases and destinations that can read a projection
    /// in place. Only consider projections after the straight-line check
    /// has ruled out escaping addresses, indirect writes and control flow.
    pub fn placement(&self, p: &Program, f: &Function) -> (Vec<Option<LocalId>>, Vec<bool>) {
        let aliases = self.aliases(f);
        let Some(body) = f.body else {
            return (aliases, vec![]);
        };
        if aliases.is_empty()
            || !f.statements.iter().any(|s| {
                matches!(s, Stmt::Assign(_, v) if self.input(v)
                .and_then(Operand::as_place).is_some_and(|v| !v.path.is_empty()))
            })
        {
            return (aliases, vec![]);
        }
        // Record the last write in execution order. A write to a sibling
        // also counts. A view must own its destination local outright.
        let mut writes = vec![(0usize, 0usize); f.locals.len()];
        for param in &f.params {
            writes[param.local.0].0 = 1;
        }
        for (i, root) in aliases.iter().enumerate() {
            if let Some(parent) = root {
                writes[i].0 = 2;
                writes[parent.0].0 = 2;
            }
        }
        let mut candidates = vec![];
        let mut pending = vec![body];
        let mut step = 0;
        while let Some(id) = pending.pop() {
            match &f.statements[id.0] {
                Stmt::Block(items) => pending.extend(items.iter().rev().copied()),
                Stmt::Assign(dst, v) => {
                    step += 1;
                    let Root::Local(x) = dst.root else {
                        return (aliases, vec![]);
                    };
                    writes[x.0].0 += 1;
                    writes[x.0].1 = step;
                    if dst.path.is_empty()
                        && let Some(place) = self.input(v).and_then(Operand::as_place)
                        && let Root::Local(y) = place.root
                        && !place.path.is_empty()
                        && !f
                            .params
                            .iter()
                            .any(|a| a.local == y && a.mode != Mode::Value)
                        && inline_path(p, f.locals[y.0].ty, &place.path)
                    {
                        candidates.push((x, y, step));
                    }
                }
                Stmt::Return(_) | Stmt::End(_) => (),
                _ => return (aliases, vec![]),
            }
        }
        let mut views = vec![false; f.locals.len()];
        for (x, y, step) in candidates {
            if writes[x.0].0 == 1 && writes[y.0].1 < step {
                views[x.0] = true;
            }
        }
        (aliases, views)
    }

    /// In a straight-line body two immutable values related by a proven
    /// identity may share storage. Never merge a local with an observable
    /// address or a write through a projection, even after its last read.
    fn aliases(&self, f: &Function) -> Vec<Option<LocalId>> {
        if self.functions.is_empty()
            || !f
                .statements
                .iter()
                .any(|s| matches!(s, Stmt::Assign(_, v) if self.input(v).is_some()))
        {
            return vec![];
        }
        let mut definitions = vec![0usize; f.locals.len()];
        let mut candidates = Vec::new();
        for param in &f.params {
            definitions[param.local.0] = if param.mode == Mode::Value { 1 } else { 2 };
        }
        for stmt in &f.statements {
            match stmt {
                Stmt::Assign(dst, v) => {
                    if let Some(x) = dst.as_local() {
                        definitions[x.0] += 1;
                        if let Some(y) = self
                            .input(v)
                            .and_then(Operand::as_place)
                            .and_then(Place::as_local)
                        {
                            candidates.push((x.0, y.0));
                        }
                    } else if let Root::Local(root) = dst.root
                        && !dst.path.contains(&Proj::Deref)
                    {
                        // Writing an inline projection rules out every
                        // edge touching its root. Independent immutable
                        // copies may still share one stack slot. Pointer
                        // writes and escaping addresses remain barriers.
                        definitions[root.0] = 2;
                    } else {
                        return vec![];
                    }
                    match v {
                        Value::Address(_) | Value::Range(..) => return vec![],
                        Value::Call(_, args) | Value::CallPtr(_, args)
                            if args.iter().any(|a| !matches!(a, Arg::Value(_))) =>
                        {
                            return vec![];
                        }
                        _ => (),
                    }
                }
                Stmt::Block(_) | Stmt::End(_) | Stmt::Return(_) => (),
                _ => return vec![],
            }
        }
        // A nested expression can allocate the outer result local
        // before its input. Equal layout and immutable definitions
        // make sharing symmetric. The backend allocates in local order,
        // so use the earliest member of each connected component and
        // compress paths as we follow them. Do not merge across a
        // disallowed edge, even when its other endpoint is immutable.
        fn root(parents: &mut [Option<LocalId>], mut i: usize) -> usize {
            while let Some(LocalId(next)) = parents[i] {
                if let Some(grandparent) = parents[next] {
                    parents[i] = Some(grandparent);
                }
                i = next;
            }
            i
        }
        let mut aliases = vec![None; f.locals.len()];
        for (x, y) in candidates {
            if definitions[x] == 1 && definitions[y] == 1 {
                let a = root(&mut aliases, x);
                let b = root(&mut aliases, y);
                if a != b {
                    aliases[a.max(b)] = Some(LocalId(a.min(b)));
                }
            }
        }
        aliases
    }

    /// A loop may initialize an array in place before a layout identity
    /// consumes it. The destination may share its slot if it is assigned
    /// exactly once, outside all branches and loops, and the source is
    /// never written afterwards. Walk in execution order, since statement
    /// IDs order children before parents but need not order siblings.
    /// The only reference argument allowed is a store the backend has
    /// proved writes a scalar directly without retaining its address.
    pub fn after_loop(
        &self,
        p: &Program,
        f: &Function,
        scalar_store: impl Fn(usize) -> bool,
    ) -> Vec<Option<LocalId>> {
        let Some(body) = f.body else { return vec![] };
        if self.functions.is_empty()
            || !f.statements.iter().any(|s| matches!(s, Stmt::Loop(..)))
            || !f
                .statements
                .iter()
                .any(|s| matches!(s, Stmt::Assign(_, v) if self.input(v).is_some()))
        {
            return vec![];
        }
        let mut writes = vec![(0usize, 0usize); f.locals.len()];
        let mut candidates = vec![];
        let mut pending = vec![(body, true)];
        let mut step = 0;
        while let Some((id, straight)) = pending.pop() {
            step += 1;
            let mut write = |place: &Place| {
                if let Root::Local(x) = place.root {
                    writes[x.0].0 += 1;
                    writes[x.0].1 = step;
                }
            };
            match &f.statements[id.0] {
                Stmt::Block(items) => pending.extend(items.iter().rev().map(|s| (*s, straight))),
                Stmt::If(_, a, b) => pending.extend([(*a, false), (*b, false)]),
                Stmt::Loop(_, inner) => pending.push((*inner, false)),
                Stmt::Assign(dst, v) => {
                    write(dst);
                    match v {
                        Value::Address(_) | Value::Range(..) | Value::CallPtr(..) => return vec![],
                        Value::Call(id, args) => match args.as_slice() {
                            [Arg::Mutable(place), Arg::Value(_)] if scalar_store(*id) => {
                                write(place)
                            }
                            _ if args.iter().all(|a| matches!(a, Arg::Value(_))) => (),
                            _ => return vec![],
                        },
                        _ => (),
                    }
                    if straight
                        && let Some(x) = dst.as_local()
                        && let Some(y) = self
                            .input(v)
                            .and_then(Operand::as_place)
                            .and_then(Place::as_local)
                        && y.0 < x.0
                        && matches!(p.types[f.locals[y.0].ty.0], Type::Array(..))
                        && !f.params.iter().any(|a| a.local == x || a.local == y)
                    {
                        candidates.push((x, y, step));
                    }
                }
                Stmt::Break(_)
                | Stmt::Continue(_)
                | Stmt::End(_)
                | Stmt::Return(_)
                | Stmt::Assert(_)
                | Stmt::Abort
                | Stmt::Unreachable => (),
                _ => return vec![],
            }
        }
        let mut aliases = vec![None; f.locals.len()];
        for (x, y, at) in candidates {
            if writes[x.0].0 == 1 && writes[y.0].1 < at {
                aliases[x.0] = Some(y);
            }
        }
        aliases
    }

    fn check(&mut self, p: &Program, layouts: &[Layout], id: usize, depth: usize) -> bool {
        if let Some(result) = self.functions[id] {
            return result;
        }
        if depth > 64 {
            return false;
        }
        self.functions[id] = Some(false);
        let f = &p.functions[id];
        let [
            Param {
                local,
                mode: Mode::Value,
            },
        ] = f.params.as_slice()
        else {
            return false;
        };
        let Some(body) = f.body else { return false };
        let a = &layouts[f.locals[local.0].ty.0];
        let b = &layouts[f.result.0];
        if !f.linkage.is_internal() || (a.size, a.align) != (b.size, b.align) {
            return false;
        }
        let mut proof = Proof {
            p,
            f,
            layouts,
            origins: vec![None; f.locals.len()],
        };
        proof.origins[local.0] = Some(Origin::default());
        let result = matches!(proof.run(body, self, depth), Some(Exit::Return));
        self.functions[id] = Some(result);
        result
    }
}

#[derive(Clone, Default, PartialEq)]
struct Origin {
    path: Vec<(Proj, u64)>,
    offset: u32,
}

struct Proof<'a> {
    p: &'a Program,
    f: &'a Function,
    layouts: &'a [Layout],
    origins: Vec<Option<Origin>>,
}

enum Exit {
    Next,
    Break(usize),
    Return,
}

impl Proof<'_> {
    fn origin(&self, calls: &Forward, o: &Operand) -> Option<Origin> {
        let place = o.as_place()?;
        let Root::Local(x) = place.root else {
            return None;
        };
        let mut from = self.origins[x.0].clone()?;
        let mut ty = self.f.locals[x.0].ty;
        for &step in &place.path {
            let next = self.p.project(ty, step)?;
            match step {
                Proj::Payload { variant, field: 0 } if matches!(self.p.types[ty.0], Type::Enum(e) if calls.payloads[e] == Some(variant)) =>
                    {}
                Proj::Field(i) => {
                    from.path
                        .push((step, self.layouts[ty.0].fields.len() as u64));
                    from.offset = from.offset.checked_add(self.layouts[ty.0].fields[i])?;
                }
                Proj::Element(Index::Literal(i)) if matches!(self.p.types[ty.0],Type::Array(_, n) if i < n) =>
                {
                    let Type::Array(_, n) = self.p.types[ty.0] else {
                        return None;
                    };
                    from.path.push((step, n));
                    from.offset = from
                        .offset
                        .checked_add(self.layouts[next.0].size.checked_mul(i.try_into().ok()?)?)?;
                }
                _ => return None,
            }
            ty = next;
        }
        Some(from)
    }

    fn product(&self, calls: &Forward, ty: TypeId, fields: &[Operand]) -> Option<Origin> {
        // The empty product has no payload or argument to read.
        if fields.is_empty() && self.layouts[ty.0].size == 0 {
            return Some(Origin::default());
        }
        let mut parent = None;
        for (i, o) in fields.iter().enumerate() {
            let mut path = self.origin(calls, o)?;
            let (step, offset) = match self.p.types[ty.0] {
                Type::Struct(_) => (Proj::Field(i), self.layouts[ty.0].fields[i]),
                Type::Array(t, _) => (
                    Proj::Element(Index::Literal(i as u64)),
                    self.layouts[t.0].size.checked_mul(i.try_into().ok()?)?,
                ),
                _ => return None,
            };
            if path.path.pop() != Some((step, fields.len() as u64)) {
                return None;
            }
            path.offset = path.offset.checked_sub(offset)?;
            if parent.as_ref().is_some_and(|p| *p != path) {
                return None;
            }
            parent = Some(path);
        }
        parent
    }

    fn run(&mut self, id: StmtId, calls: &mut Forward, depth: usize) -> Option<Exit> {
        match &self.f.statements[id.0] {
            Stmt::Block(items) => {
                for &child in items {
                    match self.run(child, calls, depth)? {
                        Exit::Next => (),
                        exit => return Some(exit),
                    }
                }
            }
            // Selection of a proved union variant erases to one
            // straight-line block, ending in a jump to the continuation.
            Stmt::Loop(label, body) => match self.run(*body, calls, depth)? {
                Exit::Break(l) if l == *label => (),
                _ => return None,
            },
            Stmt::Break(l) => return Some(Exit::Break(*l)),
            Stmt::End(x) => self.origins[x.0] = None,
            Stmt::Assign(place, v) => {
                let x = place.as_local()?;
                let ty = self.f.locals[x.0].ty;
                let from = match v {
                    Value::SlotArray(o) | Value::Use(o) => self.origin(calls, o)?,
                    Value::Enum(..) => self.origin(calls, calls.input(v)?)?,
                    Value::Struct(_, os) | Value::Array(os) => self.product(calls, ty, os)?,
                    Value::Call(g, _) if calls.check(self.p, self.layouts, *g, depth + 1) => {
                        self.origin(calls, calls.input(v)?)?
                    }
                    _ => return None,
                };
                self.origins[x.0] = Some(from);
            }
            Stmt::Return(o) if self.origin(calls, o)? == Origin::default() => {
                return Some(Exit::Return);
            }
            _ => return None,
        }
        Some(Exit::Next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(x: usize) -> Operand {
        Operand::Read(Place::local(LocalId(x)))
    }

    fn call(f: usize, x: usize) -> Value {
        Value::Call(f, vec![Arg::Value(read(x))])
    }

    fn unary(from: usize, to: usize, v: Value) -> Function {
        Function {
            name: "conversion".into(),
            linkage: Linkage::Internal,
            params: vec![Param {
                local: LocalId(0),
                mode: Mode::Value,
            }],
            result: TypeId(to),
            locals: [from, to]
                .map(|t| Local {
                    name: String::new(),
                    ty: TypeId(t),
                })
                .to_vec(),
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(Place::local(LocalId(1)), v),
                Stmt::Return(read(1)),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
        }
    }

    fn plan(p: &Program) -> Forward {
        Forward::analyze(p, &crate::native_layout::layouts(p).unwrap())
    }

    #[test]
    fn borrowed_projection_preserves_the_argument_path_and_requires_the_whole_body() {
        let mut a = Place::local(LocalId(4));
        a.path.push(Proj::Element(Index::Local(LocalId(3))));
        let mut field = Place::local(LocalId(0));
        let projection = Proj::Payload {
            variant: 1,
            field: 0,
        };
        field.path.push(projection);
        let mut f = unary(0, 1, Value::Address(field));
        let enabled = Forward {
            functions: vec![Some(false)],
            ..Default::default()
        };
        let mut expected = a.clone();
        expected.path.push(projection);
        let shared = [Arg::Shared(a.clone())];
        let exclusive = [Arg::Mutable(a)];
        assert_eq!(enabled.borrowed_place(&f, &shared), None);
        f.params[0].mode = Mode::Shared;
        assert_eq!(enabled.borrowed_place(&f, &shared), Some(expected.clone()));
        assert_eq!(Forward::default().borrowed_place(&f, &shared), None);
        assert_eq!(enabled.borrowed_place(&f, &exclusive), None);
        f.params[0].mode = Mode::Mutable;
        assert_eq!(enabled.borrowed_place(&f, &exclusive), Some(expected));
        f.statements.push(Stmt::Abort);
        f.statements[2] = Stmt::Block(vec![StmtId(3), StmtId(0), StmtId(1)]);
        assert_eq!(enabled.borrowed_place(&f, &exclusive), None);
        f.statements[2] = Stmt::Block(vec![StmtId(0), StmtId(1)]);
        f.statements[1] = Stmt::Return(read(0));
        assert_eq!(enabled.borrowed_place(&f, &exclusive), None);
        f.statements[1] = Stmt::Return(read(1));
        if let Stmt::Assign(_, Value::Address(place)) = &mut f.statements[0] {
            place.path.push(Proj::Deref);
        }
        assert_eq!(enabled.borrowed_place(&f, &exclusive), None);
    }

    #[test]
    fn slot_array_checks_each_payload_even_when_there_are_no_bytes() {
        let mut p = Program {
            types: vec![
                Type::U32,
                Type::Enum(0),
                Type::Array(TypeId(0), 0),
                Type::Array(TypeId(1), 0),
                Type::Char,
                Type::Array(TypeId(4), 0),
                Type::Array(TypeId(1), 2),
                Type::Array(TypeId(0), 2),
                Type::Bool,
                Type::Unit,
            ],
            enums: vec![Enum {
                name: "Slot".into(),
                linkage: Linkage::Internal,
                untagged: true,
                variants: vec![
                    Variant {
                        name: "Empty".into(),
                        fields: vec![],
                    },
                    Variant {
                        name: "Full".into(),
                        fields: vec![TypeId(0)],
                    },
                ],
            }],
            ..Program::default()
        };
        for (a, b) in [(2, 3), (3, 2), (7, 6), (6, 7)] {
            p.functions = vec![unary(a, b, Value::SlotArray(read(0)))];
            crate::verify(&p, 1).unwrap();
            assert!(plan(&p).input(&call(0, 0)).is_some());
        }
        for (a, b) in [(2, 2), (2, 6), (3, 5), (7, 3), (0, 1)] {
            p.functions = vec![unary(a, b, Value::SlotArray(read(0)))];
            assert!(crate::verify(&p, 1).is_err(), "{a} -> {b}");
        }
        // A product specialization checks every field in the same
        // direction, including its array leaf and the field order.
        let product = |name: &str, a, b| Struct {
            name: name.into(),
            linkage: Linkage::Internal,
            copy: false,
            discard: true,
            has_erased_fields: false,
            fields: vec![
                Field {
                    name: "a".into(),
                    ty: TypeId(a),
                },
                Field {
                    name: "b".into(),
                    ty: TypeId(b),
                },
            ],
        };
        p.structs = vec![product("P", 0, 7), product("PartialP", 1, 6)];
        p.types.extend([Type::Struct(0), Type::Struct(1)]);
        for (from, to) in [(10, 11), (11, 10)] {
            p.functions = vec![unary(from, to, Value::SlotArray(read(0)))];
            crate::verify(&p, 1).unwrap();
            assert!(plan(&p).input(&call(0, 0)).is_some());
        }
        // A view may lend the payload. Reversing either pair would
        // let an exclusive borrower create a hole in a whole value.
        p.types
            .extend([6, 7, 3, 2, 5, 11, 10].map(|i| Type::Pointer(TypeId(i))));
        p.types.extend([1, 0, 4].map(|i| Type::Slice(TypeId(i))));
        p.types
            .extend([19, 20, 21].map(|i| Type::Pointer(TypeId(i))));
        for (from, to) in [(12, 13), (14, 15), (17, 18), (22, 23)] {
            p.functions = vec![unary(from, to, Value::SlotArray(read(0)))];
            crate::verify(&p, 1).unwrap();
            p.functions = vec![unary(to, from, Value::SlotArray(read(0)))];
            assert!(crate::verify(&p, 1).is_err());
        }
        for (from, to) in [(12, 15), (14, 16), (14, 13), (22, 24), (12, 23), (22, 13)] {
            p.functions = vec![unary(from, to, Value::SlotArray(read(0)))];
            assert!(crate::verify(&p, 1).is_err());
        }
        // The storage primitive only lends one slot at a pointer.
        // It cannot invert a general product, array or slice view.
        p.types.extend([0, 1, 4].map(|i| Type::Pointer(TypeId(i))));
        p.functions = vec![unary(25, 26, Value::StorageSlot(read(0)))];
        crate::verify(&p, 1).unwrap();
        // A range may start from a slot pointer. Raw payload pointers
        // and pointers to unrelated products are not storage slices.
        let range = |lo, hi| {
            Value::Range(
                Place::local(LocalId(0)),
                Index::Literal(lo),
                Index::Literal(hi),
            )
        };
        p.functions = vec![unary(26, 19, range(1, 2))];
        crate::verify(&p, 1).unwrap();
        for (from, to, lo, hi) in [(25, 20, 1, 2), (26, 20, 1, 2), (26, 19, 2, 1)] {
            p.functions = vec![unary(from, to, range(lo, hi))];
            assert!(crate::verify(&p, 1).is_err());
        }
        for (from, to) in [
            (26, 25),
            (27, 26),
            (25, 25),
            (13, 12),
            (18, 17),
            (23, 22),
            (0, 1),
        ] {
            p.functions = vec![unary(from, to, Value::StorageSlot(read(0)))];
            assert!(crate::verify(&p, 1).is_err(), "{from} -> {to}");
        }
        // Establish a valid record conversion before mutating its
        // fields. The previous negative case must not be the failure.
        p.functions = vec![unary(17, 18, Value::SlotArray(read(0)))];
        crate::verify(&p, 1).unwrap();
        let original = p.structs.clone();
        p.structs[0].fields[1].ty = TypeId(6);
        p.structs[1].fields[1].ty = TypeId(7);
        assert!(crate::verify(&p, 1).is_err());
        p.structs.clone_from(&original);
        p.structs[1].fields[0].name = "other".into();
        assert!(crate::verify(&p, 1).is_err());
        p.structs.clone_from(&original);
        p.structs[0].has_erased_fields = true;
        assert!(crate::verify(&p, 1).is_err());
        p.structs = original;
        p.functions = vec![unary(2, 3, Value::SlotArray(read(0)))];
        p.enums[0].untagged = false;
        assert!(crate::verify(&p, 1).is_err());
        p.enums[0].untagged = true;
        p.enums[0].variants[0].fields.push(TypeId(0));
        assert!(crate::verify(&p, 1).is_err());
    }

    #[test]
    fn array_storage_is_frozen_only_after_the_loop() {
        let p = Program {
            types: vec![Type::U32, Type::Array(TypeId(0), 4)],
            functions: vec![unary(1, 1, Value::Use(read(0)))],
            ..Default::default()
        };
        let proof = plan(&p);
        let local = |i| Place::local(LocalId(i));
        let mut f = unary(1, 1, call(0, 0));
        f.params.clear();
        // Use the conversion's earlier arena ID after the loop.
        f.statements = vec![
            Stmt::Assign(local(1), call(0, 0)),
            Stmt::Assign(local(0), Value::ArrayRepeat(Operand::U32(3))),
            Stmt::Break(0),
            Stmt::Block(vec![StmtId(1), StmtId(2)]),
            Stmt::Loop(0, StmtId(3)),
            Stmt::Return(read(1)),
            Stmt::Block(vec![StmtId(4), StmtId(0), StmtId(5)]),
        ];
        f.body = Some(StmtId(6));
        let merged = |f: &Function| {
            proof
                .after_loop(&p, f, |_| false)
                .iter()
                .any(Option::is_some)
        };
        assert!(merged(&f));
        let original = f.clone();
        f.statements[6] = Stmt::Block(vec![StmtId(0), StmtId(4), StmtId(5)]);
        assert!(!merged(&f), "the source is written again");
        f = original.clone();
        f.statements[3] = Stmt::Block(vec![StmtId(1), StmtId(0), StmtId(2)]);
        f.statements[6] = Stmt::Block(vec![StmtId(4), StmtId(5)]);
        assert!(
            !merged(&f),
            "a conversion inside the loop can execute repeatedly"
        );
        for other in [
            Stmt::Assign(local(1), Value::ArrayRepeat(Operand::U32(4))),
            Stmt::Assign(local(0), Value::Address(local(1))),
            Stmt::Assign(local(0), Value::Call(0, vec![Arg::Mutable(local(1))])),
        ] {
            let mut f = original.clone();
            f.statements[1] = other;
            assert!(!merged(&f));
        }
    }

    #[test]
    fn opening_and_finishing_qualify_independently() {
        let full = Proj::Payload {
            variant: 1,
            field: 0,
        };
        let mut p = Program {
            types: vec![Type::U32, Type::Enum(0)],
            enums: vec![Enum {
                name: "Wrapper".into(),
                linkage: Linkage::Internal,
                untagged: true,
                variants: vec![
                    Variant {
                        name: "Empty".into(),
                        fields: vec![],
                    },
                    Variant {
                        name: "Full".into(),
                        fields: vec![TypeId(0)],
                    },
                ],
            }],
            functions: vec![
                unary(0, 1, Value::Enum(0, 1, vec![read(0)])),
                unary(
                    1,
                    0,
                    Value::Use(Operand::Read(Place::local(LocalId(0)).then(full))),
                ),
                unary(0, 1, call(0, 0)),
            ],
            ..Program::default()
        };
        for id in 0..3 {
            let proof = plan(&p);
            assert_eq!(proof.input(&call(id, 0)), Some(&read(0)));
        }
        p.enums[0].untagged = false;
        assert!(plan(&p).input(&call(0, 0)).is_none());
        p.enums[0].untagged = true;
        p.functions[0].statements[0] =
            Stmt::Assign(Place::local(LocalId(1)), Value::Enum(0, 0, vec![]));
        assert!(plan(&p).input(&call(2, 0)).is_none());
    }

    #[test]
    fn equal_size_cannot_hide_an_omitted_field() {
        let record = |fields: &[usize]| Struct {
            name: "Record".into(),
            linkage: Linkage::Internal,
            copy: true,
            discard: true,
            has_erased_fields: false,
            fields: fields
                .iter()
                .enumerate()
                .map(|(i, t)| Field {
                    name: i.to_string(),
                    ty: TypeId(*t),
                })
                .collect(),
        };
        let field = |i| Operand::Read(Place::local(LocalId(0)).then(Proj::Field(i)));
        let p = Program {
            types: vec![
                Type::U32,
                Type::Bool,
                Type::Struct(0),
                Type::Struct(1),
                Type::Array(TypeId(0), 0),
            ],
            structs: vec![record(&[0, 1, 1]), record(&[0, 1])],
            functions: vec![
                unary(2, 3, Value::Struct(1, vec![field(0), field(1)])),
                unary(4, 4, Value::Array(vec![])),
            ],
            ..Program::default()
        };
        let layouts = crate::native_layout::layouts(&p).unwrap();
        assert_eq!(layouts[2].size, layouts[3].size);
        let proof = Forward::analyze(&p, &layouts);
        assert!(proof.input(&call(0, 0)).is_none());
        assert!(proof.input(&call(1, 0)).is_some());
    }

    #[test]
    fn conversion_may_read_an_inline_projection_only_after_the_last_write() {
        let p = Program {
            types: vec![Type::U32, Type::Array(TypeId(0), 2), Type::Slice(TypeId(0))],
            functions: vec![unary(0, 0, Value::Use(read(0)))],
            ..Program::default()
        };
        let projection = Place::local(LocalId(0)).element(Index::Literal(1));
        let load = Value::Call(0, vec![Arg::Value(Operand::Read(projection.clone()))]);
        let mut f = unary(1, 0, load);
        f.statements
            .push(Stmt::Assign(projection, Value::Use(Operand::U32(4))));
        f.statements[2] = Stmt::Block(vec![StmtId(3), StmtId(0), StmtId(1)]);
        let proof = plan(&p);
        assert_eq!(proof.placement(&p, &f).1, [false, true]);
        f.statements[2] = Stmt::Block(vec![StmtId(0), StmtId(3), StmtId(1)]);
        assert_eq!(proof.placement(&p, &f).1, [false, false]);
        f.statements[2] = Stmt::Block(vec![StmtId(3), StmtId(0), StmtId(1)]);
        f.params[0].mode = Mode::Mutable;
        assert_eq!(proof.placement(&p, &f).1, [false, false]);
        f.params[0].mode = Mode::Value;
        f.locals[0].ty = TypeId(2);
        assert_eq!(proof.placement(&p, &f).1, [false, false]);
    }

    #[test]
    fn a_projected_write_keeps_the_original_separate_from_its_immutable_copies() {
        let proof = Forward {
            functions: vec![Some(true)],
            ..Forward::default()
        };
        let mut f = unary(0, 0, call(0, 0));
        f.locals.push(f.locals[0].clone());
        let element = |i| Place::local(LocalId(i)).element(Index::Literal(0));
        let update = |place| Stmt::Assign(place, Value::Use(Operand::Read(element(0))));
        f.statements = vec![
            Stmt::Assign(Place::local(LocalId(1)), call(0, 0)),
            update(element(0)),
            Stmt::Assign(Place::local(LocalId(2)), call(0, 1)),
            Stmt::Return(read(2)),
            Stmt::Block((0..4).map(StmtId).collect()),
        ];
        f.body = Some(StmtId(4));
        assert_eq!(proof.aliases(&f), [None, None, Some(LocalId(1))]);
        f.statements[1] = update(element(1));
        assert!(proof.aliases(&f).iter().all(Option::is_none));
        f.statements[1] = update(Place::local(LocalId(0)).deref());
        assert!(proof.aliases(&f).is_empty());
    }

    #[test]
    fn nested_identity_calls_can_allocate_the_result_first() {
        let proof = Forward {
            functions: vec![Some(true)],
            ..Forward::default()
        };
        let mut f = unary(0, 0, call(0, 2));
        f.locals.push(f.locals[0].clone());
        f.locals.push(f.locals[0].clone());
        // Execution order is 0 -> 3 -> 2 -> 1, opposite to the
        // allocation order of the three temporaries.
        f.statements = vec![
            Stmt::Assign(Place::local(LocalId(3)), call(0, 0)),
            Stmt::Assign(Place::local(LocalId(2)), call(0, 3)),
            Stmt::Assign(Place::local(LocalId(1)), call(0, 2)),
            Stmt::Return(read(1)),
            Stmt::Block((0..4).map(StmtId).collect()),
        ];
        f.body = Some(StmtId(4));
        assert_eq!(
            proof.aliases(&f),
            [None, Some(LocalId(0)), Some(LocalId(0)), Some(LocalId(0))]
        );
        f.statements
            .push(Stmt::Assign(Place::local(LocalId(2)), Value::Use(read(1))));
        assert_eq!(proof.aliases(&f), [None, None, None, Some(LocalId(0))]);
        f.statements.push(Stmt::Assign(
            Place::local(LocalId(2)),
            Value::Address(Place::local(LocalId(3))),
        ));
        assert!(proof.aliases(&f).is_empty());
    }

    #[test]
    fn inspect_every_path_and_preserve_effects() {
        let at = |i| Operand::Read(Place::local(LocalId(0)).then(Proj::Element(Index::Literal(i))));
        let mut p = Program {
            types: vec![Type::U32, Type::Array(TypeId(0), 2)],
            functions: vec![
                unary(1, 1, Value::Array(vec![at(0), at(1)])),
                unary(1, 1, Value::Array(vec![at(1), at(0)])),
                unary(1, 1, Value::Array(vec![at(0), at(0)])),
                unary(1, 1, call(3, 0)),
                unary(1, 1, call(0, 0)),
            ],
            ..Program::default()
        };
        let proof = plan(&p);
        assert!(proof.input(&call(0, 0)).is_some());
        for id in 1..=3 {
            assert!(proof.input(&call(id, 0)).is_none());
        }
        let f = &mut p.functions[4];
        assert_eq!(proof.aliases(f), [None, Some(LocalId(0))]);
        f.statements
            .push(Stmt::Assign(Place::local(LocalId(0)), Value::Use(read(1))));
        assert!(proof.aliases(f).iter().all(Option::is_none));
        f.statements[3] = Stmt::Assign(
            Place::local(LocalId(1)),
            Value::Call(0, vec![Arg::Mutable(Place::local(LocalId(0)))]),
        );
        assert!(proof.aliases(f).is_empty());
        let f = &mut p.functions[0];
        f.statements.push(Stmt::Abort);
        f.statements[2] = Stmt::Block(vec![StmtId(0), StmtId(3), StmtId(1)]);
        assert!(plan(&p).input(&call(0, 0)).is_none());
    }
}
