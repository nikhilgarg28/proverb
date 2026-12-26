use super::*;
use std::collections::{HashMap, HashSet};

// The index owns its keys so keeping it cannot pin a previous linked image.
pub(super) type TypeIndex = proverb_core::intern::FxMap<Type, TypeId>;
type Patch<'a> = (&'a chapter13::LinkedPatch, &'a Arc<TypeIndex>);

/// Check runtime types, IDs and structured control flow. This deliberately does
/// not re-prove ownership, initialization, contracts or pointer validity: only
/// checked core may be erased. An error here is a compiler invariant failure.
pub fn verify(p: &Program, threads: usize) -> Result<()> {
    verify_after(p, None, None, threads).map(|_| ())
}

pub(super) fn verify_after(
    p: &Program,
    previous: Option<&Program>,
    patch: Option<Patch<'_>>,
    threads: usize,
) -> Result<(usize, Arc<TypeIndex>)> {
    verify_program(p, threads, false, previous, patch)
        .map_err(|e| format!("invalid runtime IR: {e}"))
}
pub(super) fn verify_unit(unit: &Unit, threads: usize) -> Result<()> {
    verify_program(unit.program(), threads, true, None, None)
        .map(|_| ())
        .map_err(|e| format!("invalid native unit: {e}"))
}

fn parameters(f: &Function) -> impl Iterator<Item = (Mode, TypeId)> + '_ {
    f.params.iter().map(|a| (a.mode, f.locals[a.local.0].ty))
}

pub(super) fn same_signature(a: &Function, b: &Function) -> bool {
    a.result == b.result && parameters(a).eq(parameters(b))
}

// Match Localize::import and the signature implicit in a function
// address. Parameter names, local positions and statements stay private.
pub(super) fn same_import(a: &Function, b: &Function) -> bool {
    a.name == b.name
        && a.linkage == b.linkage
        && a.body.is_some() == b.body.is_some()
        && super::verify::same_signature(a, b)
}

/// Compare only after verification has validated every parameter slot.
/// A local link fixes aggregate fields and generated names. This projection
/// covers both foreign publication and all imports of unchanged native units.
pub(super) fn stable_imports(patch: &chapter13::LinkedPatch, ir: &Program) -> bool {
    patch
        .replaced()
        .all(|(id, old)| same_import(old, &ir.functions[id]))
}

// Successful type lookups stay valid on extension because check_types
// rejects duplicate keys. Body checking reads field types, never a
// struct's publication linkage. Foreign validation runs independently.
fn stable_types(old: &Program, p: &Program) -> bool {
    old.target == p.target
        && p.types.starts_with(&old.types)
        && p.enums.starts_with(&old.enums)
        && p.structs.len() >= old.structs.len()
        && old
            .structs
            .iter()
            .zip(&p.structs)
            .all(|(a, b)| a.fields == b.fields)
}

// Both arenas have validated parameter slots. A body reads only the
// signatures and static types at its own direct references. In particular
// a function address reads the same signature as a direct call.
fn changed_bodies(old: &Program, p: &Program) -> Vec<usize> {
    let functions: Vec<_> = old
        .functions
        .iter()
        .enumerate()
        .map(|(i, a)| p.functions.get(i).is_none_or(|b| !same_signature(a, b)))
        .collect();
    let statics: Vec<_> = old
        .statics
        .iter()
        .enumerate()
        .map(|(i, a)| p.statics.get(i).is_none_or(|b| a.ty != b.ty))
        .collect();
    dependent_bodies(p, &functions, &statics, |i, f| {
        old.functions.get(i) != Some(f)
    })
}

fn dependent_bodies(
    p: &Program,
    functions: &[bool],
    statics: &[bool],
    edited: impl Fn(usize, &Function) -> bool,
) -> Vec<usize> {
    let changed = functions.contains(&true) || statics.contains(&true);
    let mut dirty = Vec::new();
    for (i, f) in p.functions.iter().enumerate() {
        let mut check = edited(i, f);
        if changed && !check {
            references(f, |r| {
                check |= match r {
                    Reference::Function(id) => functions[id],
                    Reference::Static(id) => statics[id],
                };
            });
        }
        if check {
            dirty.push(i);
        }
    }
    dirty
}

fn check_types(p: &Program, valid_ty: impl Fn(TypeId) -> Result<()>) -> Result<TypeIndex> {
    let mut types = TypeIndex::with_capacity_and_hasher(p.types.len(), Default::default());
    for (i, t) in p.types.iter().enumerate() {
        if types.insert(t.clone(), TypeId(i)).is_some() {
            return Err(format!("type {i}: duplicate interned type"));
        }
        match t {
            Type::Float(w) if !matches!(w, 32 | 64) => {
                return Err(format!("type {i}: unsupported floating-point width"));
            }
            Type::Integer { bits, signed }
                if !matches!(bits, 8 | 16 | 32 | 64 | 128) || (*bits == 32 && !signed) =>
            {
                return Err(format!("type {i}: invalid or noncanonical integer type"));
            }
            Type::Array(_, n) if p.pointer_bits() == 32 && u32::try_from(*n).is_err() => {
                return Err(format!("type {i}: array length exceeds usize"));
            }
            Type::Array(t, _) | Type::Slice(t) if t.0 >= i => {
                return Err(format!("type {i}: element must precede its container type"));
            }
            Type::FnPtr(args, ret) if ret.0 >= i || args.iter().any(|(_, t)| t.0 >= i) => {
                return Err(format!(
                    "type {i}: signature types must precede the function pointer"
                ));
            }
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
    for t in [Type::U32, Type::Bool, Type::Unit] {
        if !types.contains_key(&t) {
            return Err(format!("missing primitive type {t:?}"));
        }
    }
    for (s, d) in p.structs.iter().enumerate() {
        if !types.contains_key(&Type::Struct(s)) {
            return Err(format!("{}: missing struct type", d.name));
        }
        if d.align.is_some_and(|n| !n.is_power_of_two()) {
            return Err(format!("{}: alignment is not a power of two", d.name));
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
    let mut work = Vec::new();
    for root in 0..p.types.len() {
        if state[root] == 2 {
            continue;
        }
        work.push((TypeId(root), false));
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
                Type::Array(t, _) => work.push((t, false)),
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
    Ok(types)
}

fn verify_program(
    p: &Program,
    threads: usize,
    imports: bool,
    previous: Option<&Program>,
    patch: Option<Patch<'_>>,
) -> Result<(usize, Arc<TypeIndex>)> {
    if p.generated_symbols
        .last_key_value()
        .is_some_and(|(&id, _)| id >= p.functions.len())
    {
        return Err("generated symbol without a function".into());
    }
    if p.generated_data
        .last_key_value()
        .is_some_and(|(&id, _)| id >= p.statics.len())
    {
        return Err("generated symbol without a static".into());
    }
    let valid_ty = |t: TypeId| -> Result<()> {
        if t.0 >= p.types.len() {
            Err(format!("unknown type {}", t.0))
        } else {
            Ok(())
        }
    };
    // Linker patches can update functions and scalar initializers only.
    // A full link must check the complete table even if its length matches.
    let (patch, types) = match patch {
        Some((delta, prior)) => (Some(delta), prior.clone()),
        None => (None, Arc::new(check_types(p, valid_ty)?)),
    };
    // Static method tables and calls both refer to parameter slots.
    // A local patch retains all other declarations against the same
    // type table. Check every new signature before looking up addresses.
    let slots = patch.map(|change| change.functions.as_slice());
    for job in 0..slots.map_or(p.functions.len(), <[usize]>::len) {
        let f = &p.functions[slots.map_or(job, |ids| ids[job])];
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
            if let Some(limits) = a.limits {
                let bits = p.types[f.locals[a.local.0].ty.0].unsigned_bits();
                let max = bits.map(IntegerValue::unsigned_max);
                if a.mode != Mode::Value || max.and_then(|max| limits.within(max)) != Some(limits) {
                    return Err(format!("{}: limits do not fit the parameter", f.name));
                }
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
    // A table can take the address of any function. Only an exact
    // linker patch with unchanged signatures preserves both the table
    // checks and the body checks. Validate new parameter slots first.
    let local = patch.filter(|change| {
        change
            .replaced()
            .all(|(i, old)| same_signature(old, &p.functions[i]))
    });
    // Static initializers are closed constants in the represented fragment.
    let empty = Function {
        name: String::new(),
        linkage: Linkage::Internal,
        params: vec![],
        result: types[&Type::Unit],
        locals: vec![],
        body: None,
        statements: vec![],
    };
    let constants = Verify {
        p,
        f: &empty,
        types: &types,
    };
    let data = local.map(|change| change.statics.as_slice());
    for job in 0..data.map_or(p.statics.len(), <[usize]>::len) {
        let s = &p.statics[data.map_or(job, |ids| ids[job])];
        valid_ty(s.ty)?;
        // Only a unit bound to a verified recipe may import image data.
        if imports {
            if !s.init.is_empty() {
                return Err(format!("{}: image import has an initializer", s.name));
            }
            continue;
        }
        // A static holds closed constants: one scalar, the elements of an
        // array, or the fields of a struct, each a constant or a function
        // address (a member table of a shared generic body).
        if s.init.iter().any(|o| matches!(o, Operand::Read(_))) {
            return Err(format!(
                "{}: static initializer is not a closed constant",
                s.name
            ));
        }
        match p.types[s.ty.0] {
            Type::Array(t, n) => constants.initializer(s, std::iter::repeat_n(t, n as usize))?,
            Type::Struct(i) => {
                constants.initializer(s, p.structs[i].fields.iter().map(|f| f.ty))?
            }
            _ => constants.initializer(s, std::iter::once(s.ty))?,
        }
    }
    // Keep the original diagnostic order. The cold path needs no index list.
    let dirty = if let Some(change) = local {
        Some(std::borrow::Cow::Borrowed(change.functions.as_slice()))
    } else if let Some(change) = patch {
        // Same type and data slots. A changed signature still invalidates
        // unchanged callers and every body taking its address.
        let mut functions = vec![false; p.functions.len()];
        for (id, old) in change.replaced() {
            functions[id] = !same_signature(old, &p.functions[id]);
        }
        let statics = vec![false; p.statics.len()];
        Some(std::borrow::Cow::Owned(dependent_bodies(
            p,
            &functions,
            &statics,
            |i, _| change.functions.binary_search(&i).is_ok(),
        )))
    } else {
        previous
            .filter(|old| stable_types(old, p))
            .map(|old| std::borrow::Cow::Owned(changed_bodies(old, p)))
    };
    let jobs = dirty.as_ref().map_or(p.functions.len(), |ids| ids.len());
    proverb_work::try_for_each_index(jobs, threads, |job| {
        let id = dirty.as_ref().map_or(job, |d| d[job]);
        let f = &p.functions[id];
        Verify {
            p,
            f,
            types: &types,
        }
        .body()
        .map_err(|e| format!("{}: {e}", f.name))
    })?;
    Ok((p.functions.len() - jobs, types))
}
struct Verify<'a> {
    p: &'a Program,
    f: &'a Function,
    types: &'a TypeIndex,
}
impl Verify<'_> {
    fn index(&self, i: Index) -> Result<()> {
        let ty = match i {
            Index::Literal(_) => return Ok(()),
            Index::Local(l) => self.local(l)?,
            Index::Deref(l) => self.pointee(l)?,
        };
        if !matches!(
            self.p.types[ty.0],
            Type::U32
                | Type::Integer {
                    bits: 64,
                    signed: false
                }
        ) {
            return Err("index requires u32 or a 64-bit unsigned integer".into());
        }
        Ok(())
    }
    fn element(&self, t: TypeId, i: Index) -> Result<TypeId> {
        self.index(i)?;
        match self.p.types[t.0] {
            Type::Array(t, n) => {
                if let Index::Literal(i) = i
                    && i >= n
                {
                    return Err("literal element index is out of bounds".into());
                }
                Ok(t)
            }
            Type::Slice(t) => Ok(t),
            _ => Err("element projection requires an array or slice".into()),
        }
    }
    fn static_ty(&self, id: usize) -> Result<TypeId> {
        self.p
            .statics
            .get(id)
            .map(|s| s.ty)
            .ok_or_else(|| format!("unknown static {id}"))
    }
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
    fn place(&self, p: &Place) -> Result<TypeId> {
        let mut ty = match p.root {
            Root::Local(l) => self.local(l)?,
            Root::Static(i) => self.static_ty(i)?,
        };
        for &proj in &p.path {
            ty = match proj {
                Proj::Element(ix) => self.element(ty, ix)?,
                Proj::Deref => self.p.project(ty, proj).ok_or("dereference of a non-pointer")?,
                Proj::Field(field) => self
                    .p
                    .project(ty, proj)
                    .ok_or_else(|| format!("field {field} of a non-struct or unknown field"))?,
                Proj::Payload { variant, field } => self.p.project(ty, proj).ok_or_else(|| {
                    format!("payload field {field} of variant {variant} of a non-enum or unknown variant")
                })?,
            };
        }
        Ok(ty)
    }
    fn operand(&self, o: &Operand) -> Result<TypeId> {
        match *o {
            Operand::Integer {
                bits,
                signed,
                value,
            } => {
                if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
                    return Err("invalid integer width".into());
                }
                if !value.fits(bits, signed) {
                    return Err("integer constant is out of range".into());
                }
                self.ty(if bits == 32 && !signed {
                    Type::U32
                } else {
                    Type::Integer { bits, signed }
                })
            }
            Operand::Function(id) => {
                let f = self
                    .p
                    .functions
                    .get(id)
                    .ok_or_else(|| format!("unknown function {id}"))?;
                self.ty(f.pointer_type())
            }
            Operand::Read(ref p) => self.place(p),
            Operand::U32(_) => self.ty(Type::U32),
            Operand::Bool(_) => self.ty(Type::Bool),
            Operand::Char(n) => {
                if char::from_u32(n).is_none() {
                    return Err("character literal is not a Unicode scalar value".into());
                }
                self.ty(Type::Char)
            }
            Operand::Unit => self.ty(Type::Unit),
            Operand::SizeOf(t) | Operand::AlignOf(t) => {
                if t.0 >= self.p.types.len() {
                    return Err(format!("unknown type {}", t.0));
                }
                self.ty(self.p.usize_type())
            }
            Operand::IsPointer(t) => {
                if t.0 >= self.p.types.len() {
                    return Err(format!("unknown type {}", t.0));
                }
                self.ty(Type::Bool)
            }
        }
    }
    /// `usize` of the program's target: sizes, alignments, byte counts
    /// and slot marks.
    fn word(&self) -> Result<TypeId> {
        self.ty(self.p.usize_type())
    }
    fn pointer(&self, o: &Operand) -> Result<TypeId> {
        let t = self.operand(o)?;
        if !matches!(self.p.types[t.0], Type::Pointer(_)) {
            return Err("a byte offset or copy needs a pointer".into());
        }
        Ok(t)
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
    fn initializer(&self, s: &Static, parts: impl ExactSizeIterator<Item = TypeId>) -> Result<()> {
        if s.init.len() != parts.len() {
            return Err(format!(
                "{}: static initializer length differs from its type",
                s.name
            ));
        }
        self.operands(&s.init, parts)
    }
    fn operands(&self, values: &[Operand], types: impl IntoIterator<Item = TypeId>) -> Result<()> {
        let mut types = types.into_iter();
        for v in values {
            let t = types.next().ok_or("too many aggregate fields")?;
            self.expect(self.operand(v)?, t)?;
        }
        if types.next().is_some() {
            return Err("missing aggregate fields".into());
        }
        Ok(())
    }
    /// The backends implement not, negation and conversion only up to 64
    /// bits so far (`issues/ir-primitive-modes.md`).
    fn pointee(&self, l: LocalId) -> Result<TypeId> {
        match self.p.types[self.local(l)?.0] {
            Type::Pointer(t) => Ok(t),
            _ => Err("load or store requires a pointer".into()),
        }
    }
    fn value(&self, v: &Value, expected: TypeId) -> Result<TypeId> {
        match v {
            Value::Array(os) => {
                let Type::Array(t, n) = self.p.types[expected.0] else {
                    return Err("array literal assigned to a non-array".into());
                };
                if os.len() as u64 != n {
                    return Err("array literal length differs from its type".into());
                }
                self.operands(os, std::iter::repeat_n(t, os.len()))?;
                Ok(expected)
            }
            Value::ArrayRepeat(o) => {
                let Type::Array(t, n) = self.p.types[expected.0] else {
                    return Err("repetition assigned to a non-array".into());
                };
                if n == 0 {
                    return Err("repetition requires a positive length".into());
                }
                self.expect(self.operand(o)?, t)?;
                Ok(expected)
            }
            Value::Range(p, lo, hi) => {
                self.index(*lo)?;
                self.index(*hi)?;
                let t = match self.p.types[self.place(p)?.0] {
                    Type::Array(t, n) => {
                        if matches!(hi, Index::Literal(i) if *i > n)
                            || matches!(lo, Index::Literal(i) if *i > n)
                        {
                            return Err("literal range endpoint is out of bounds".into());
                        }
                        t
                    }
                    Type::Slice(t) => t,
                    _ => return Err("range requires an array or slice".into()),
                };
                if let (Index::Literal(a), Index::Literal(b)) = (lo, hi)
                    && a > b
                {
                    return Err("reversed literal range".into());
                }
                self.ty(Type::Slice(t))
            }
            Value::Len(p, bits) => {
                if !matches!(
                    self.p.types[self.place(p)?.0],
                    Type::Array(..) | Type::Slice(_)
                ) {
                    return Err("length requires an array or slice".into());
                }
                match bits {
                    32 => self.ty(Type::U32),
                    64 => self.ty(Type::Integer {
                        bits: 64,
                        signed: false,
                    }),
                    _ => Err("invalid length width".into()),
                }
            }
            Value::CallPtr(o, args) => {
                let Type::FnPtr(params, result) = &self.p.types[self.operand(o)?.0] else {
                    return Err("indirect call requires a function pointer".into());
                };
                self.arguments(args, params.iter().copied())?;
                Ok(*result)
            }
            Value::Use(o) => self.operand(o),
            Value::CharConversion(o) => match self.p.types[self.operand(o)?.0] {
                Type::Char => self.ty(Type::U32),
                Type::U32 => self.ty(Type::Char),
                _ => Err("character conversion requires char or u32".into()),
            },
            Value::FloatBitConversion(o) => match self.p.types[self.operand(o)?.0] {
                Type::U32 => self.ty(Type::Float(32)),
                Type::Integer {
                    bits: 64,
                    signed: false,
                } => self.ty(Type::Float(64)),
                Type::Float(32) => self.ty(Type::U32),
                Type::Float(64) => self.ty(Type::Integer {
                    bits: 64,
                    signed: false,
                }),
                _ => Err("invalid float bit conversion".into()),
            },
            Value::Prim(op, mode, a, b) => {
                let a = self.operand(a)?;
                let b = self.operand(b)?;
                let integer =
                    |t: TypeId| matches!(self.p.types[t.0], Type::U32 | Type::Integer { .. });
                let (is_char, is_bool) = (
                    self.p.types[a.0] == Type::Char,
                    self.p.types[a.0] == Type::Bool,
                );
                let arithmetic = matches!(
                    op,
                    Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod | Op::Shl | Op::Shr
                );
                if !arithmetic && *mode != Overflow::Checked {
                    return Err("only arithmetic carries an overflow mode".into());
                }
                // A flag is whether `+ - * <<` overflowed.
                let flag = *mode == Overflow::Flag;
                if flag && !matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Shl) {
                    return Err("only + - * << have an overflow flag".into());
                }
                // A shift's count is an integer of any type; its meaning is
                // the mathematical one (issues/ir-primitive-modes.md).
                if matches!(op, Op::Shl | Op::Shr) {
                    if !integer(a) || !integer(b) {
                        return Err(
                            "primitive type mismatch: a shift requires integer operands".into()
                        );
                    }
                    return if flag { self.ty(Type::Bool) } else { Ok(a) };
                }
                self.expect(b, a)?;
                let bitwise = matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor);
                if !(integer(a)
                    || ((bitwise || op.is_comparison()) && is_bool)
                    || (op.is_comparison() && is_char))
                {
                    return Err("primitive type mismatch: requires integer operands (or bool for comparisons and bitwise operations)".into());
                }
                if op.is_comparison() || flag {
                    self.ty(Type::Bool)
                } else {
                    Ok(a)
                }
            }
            Value::Count(_, o) => {
                let t = self.operand(o)?;
                match self.p.types[t.0] {
                    Type::U32 | Type::Integer { signed: false, .. } => self.ty(Type::U32),
                    _ => Err("a bit count requires an unsigned integer".into()),
                }
            }
            Value::Not(o) => {
                let t = self.operand(o)?;
                match self.p.types[t.0] {
                    Type::U32 | Type::Integer { .. } | Type::Bool => Ok(t),
                    _ => Err("not requires an integer or bool".into()),
                }
            }
            Value::Neg(mode, o) => {
                let t = self.operand(o)?;
                match self.p.types[t.0] {
                    Type::Integer { signed: true, .. } if *mode == Overflow::Flag => {
                        self.ty(Type::Bool)
                    }
                    Type::Integer { signed: true, .. } => Ok(t),
                    _ => Err("negation requires a signed integer".into()),
                }
            }
            Value::Convert(mode, o, to) => {
                let from = self.operand(o)?;
                let integer = |t: TypeId| {
                    matches!(
                        self.p.types.get(t.0),
                        Some(Type::U32 | Type::Integer { .. })
                    )
                };
                if !integer(from) || !integer(*to) {
                    return Err("conversion requires integers".into());
                }
                if *mode == Overflow::Flag {
                    self.ty(Type::Bool)
                } else {
                    Ok(*to)
                }
            }
            Value::Call(id, args) => {
                let f = self
                    .p
                    .functions
                    .get(*id)
                    .ok_or_else(|| format!("unknown function {id}"))?;
                self.arguments(args, parameters(f))?;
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
            Value::Address(p) => self.ty(Type::Pointer(self.place(p)?)),
            Value::Load(l) => self.pointee(*l),
            Value::PointerCast(o, to) => {
                let from = self.operand(o)?;
                if !matches!(self.p.types[from.0], Type::Pointer(_))
                    || !matches!(self.p.types.get(to.0), Some(Type::Pointer(_)))
                {
                    return Err("layout casts require object pointer types".into());
                }
                Ok(*to)
            }
            Value::IsNull(o) => {
                self.pointer(o)?;
                self.ty(Type::Bool)
            }
            Value::PointerAddress(o) => {
                self.pointer(o)?;
                self.ty(Type::Integer {
                    bits: 64,
                    signed: false,
                })
            }
            Value::AddressPointer(o) => {
                let word = Type::Integer {
                    bits: 64,
                    signed: false,
                };
                self.expect(self.operand(o)?, self.ty(word)?)?;
                if !matches!(self.p.types.get(expected.0), Some(Type::Pointer(_))) {
                    return Err("an address assigned to a non-pointer".into());
                }
                Ok(expected)
            }
            Value::Slot(size, align) | Value::TryAlloc(size, align) => {
                self.expect(self.operand(size)?, self.word()?)?;
                self.expect(self.operand(align)?, self.word()?)?;
                if !matches!(self.p.types.get(expected.0), Some(Type::Pointer(_))) {
                    return Err("storage assigned to a non-pointer".into());
                }
                Ok(expected)
            }
            Value::EmptyPtr | Value::NullPtr => {
                if !matches!(self.p.types.get(expected.0), Some(Type::Pointer(_))) {
                    return Err(
                        "an empty or null pointer requires an object pointer destination".into(),
                    );
                }
                Ok(expected)
            }
            Value::SlotMark => self.word(),
            Value::Offset(base, bytes) => {
                self.pointer(base)?;
                self.expect(self.operand(bytes)?, self.word()?)?;
                if !matches!(self.p.types.get(expected.0), Some(Type::Pointer(_))) {
                    return Err("a byte offset assigned to a non-pointer".into());
                }
                Ok(expected)
            }
        }
    }
    fn arguments(
        &self,
        args: &[Arg],
        params: impl IntoIterator<Item = (Mode, TypeId)>,
    ) -> Result<()> {
        let mut params = params.into_iter();
        for arg in args {
            let (expected_mode, expected_ty) = params
                .next()
                .ok_or("call argument count differs from signature")?;
            let (mode, ty) = match arg {
                Arg::Value(o) => (Mode::Value, self.operand(o)?),
                Arg::Shared(p) => (Mode::Shared, self.place(p)?),
                Arg::Mutable(p) => {
                    self.writable(p)?;
                    (Mode::Mutable, self.place(p)?)
                }
            };
            if mode != expected_mode {
                return Err("call argument mode differs from signature".into());
            }
            self.expect(ty, expected_ty)?;
        }
        if params.next().is_some() {
            return Err("call argument count differs from signature".into());
        }
        Ok(())
    }
    fn writable(&self, p: &Place) -> Result<()> {
        if matches!(p.root, Root::Static(_)) && !p.path.contains(&Proj::Deref) {
            Err("static storage is read-only".into())
        } else {
            Ok(())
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
                    Stmt::Assign(p, v) => {
                        self.writable(p)?;
                        let t = self.place(p)?;
                        self.expect(self.value(v, t)?, t)?;
                    }
                    Stmt::If(o, a, b) => {
                        self.expect(self.operand(o)?, self.ty(Type::Bool)?)?;
                        child(*b)?;
                        child(*a)?;
                    }
                    Stmt::Case(_, arms)
                    | Stmt::CasePlace(_, arms)
                    | Stmt::CaseMove(_, arms)
                    | Stmt::CaseShared(_, arms) => {
                        let (ty, tag_only) = match s {
                            Stmt::Case(o, _) => (self.operand(o)?, false),
                            Stmt::CasePlace(p, _) => (self.place(p)?, true),
                            Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                                (self.place(p)?, false)
                            }
                            _ => unreachable!(),
                        };
                        let Type::Enum(e) = self.p.types[ty.0] else {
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
                            // An arm binds its whole payload, or leaves the
                            // scrutinee alone and binds nothing.
                            let whole = !tag_only && arm.binds.len() == v.fields.len();
                            if !arm.binds.is_empty() && !whole {
                                return Err("case binding count differs from variant".into());
                            }
                            let mut binds = HashSet::new();
                            for (&l, &t) in arm.binds.iter().zip(&v.fields) {
                                if !binds.insert(l) {
                                    return Err("duplicate case binding".into());
                                }
                                let field = if matches!(s, Stmt::CaseShared(..)) {
                                    self.pointee(l)?
                                } else {
                                    self.local(l)?
                                };
                                self.expect(field, t)?;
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
                    Stmt::Return(o) => self.expect(self.operand(o)?, self.f.result)?,
                    Stmt::Unreachable | Stmt::Abort => (),
                    Stmt::End(l) => {
                        self.local(*l)?;
                    }
                    Stmt::Assert(o) => self.expect(self.operand(o)?, self.ty(Type::Bool)?)?,
                    Stmt::Store(l, o) => self.expect(self.operand(o)?, self.pointee(*l)?)?,
                    Stmt::Free(o) => {
                        self.pointer(o)?;
                    }
                    Stmt::SlotRelease(mark) => self.expect(self.operand(mark)?, self.word()?)?,
                    Stmt::Asm(asm) => {
                        for r in &asm.registers {
                            if r.output.is_some() && !r.changed {
                                return Err("an asm block stores a register it leaves alone".into());
                            }
                            // The frame pointer: LLVM and Cranelift can't give
                            // it up, and C compilers crash on it or lose what
                            // they keep in it.
                            if ["rbp", "x29", "s0"].contains(&r.name.as_str()) {
                                return Err(format!("asm code can't use {} yet", r.name));
                            }
                            for p in r.input.iter().chain(&r.output) {
                                let ty = self.place(p)?;
                                if !matches!(self.p.types[ty.0], Type::Integer { bits: 64, .. }) {
                                    return Err("a register holds no 8-byte integer".into());
                                }
                            }
                        }
                        if asm.arch == "riscv64"
                            && let Some(line) = too_far(&asm.lines)
                        {
                            return Err(format!("the label of `{line}` is too far away"));
                        }
                        for m in &asm.memory {
                            match m {
                                AsmMemory::Place { place, .. } => {
                                    self.place(place)?;
                                }
                                AsmMemory::Address { ty, .. } => {
                                    self.p.types.get(ty.0).ok_or("unknown type")?;
                                }
                            }
                        }
                    }
                    Stmt::CopyBytes(dst, src, n) | Stmt::MoveBytes(dst, src, n) => {
                        self.pointer(dst)?;
                        self.pointer(src)?;
                        self.expect(self.operand(n)?, self.word()?)?;
                    }
                    Stmt::SetBytes(dst, b, n) => {
                        self.pointer(dst)?;
                        self.expect(
                            self.operand(b)?,
                            self.ty(Type::Integer {
                                bits: 8,
                                signed: false,
                            })?,
                        )?;
                        self.expect(self.operand(n)?, self.word()?)?;
                    }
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

/// A jump of riscv64 code whose label could be out of its reach. The assembler
/// would write more than one instruction for it. Each instruction counts 4
/// bytes, though it can have 2 (`asm.exact`).
fn too_far(lines: &[String]) -> Option<&str> {
    // how many instructions stand before each line
    let mut before = vec![];
    let mut labels = HashMap::new();
    for line in lines {
        before.push(before.len() as i64 - labels.len() as i64);
        if let Some(label) = line.strip_suffix(':') {
            labels.insert(label, before[before.len() - 1]);
        }
    }
    let far = lines.iter().zip(&before).find(|(line, at)| {
        let last = line.split([' ', ',']).next_back().unwrap_or_default();
        let target = last.strip_suffix(['b', 'f']).and_then(|l| labels.get(l));
        let reach = if line.starts_with("j ") {
            1 << 20
        } else {
            1 << 12
        };
        target.is_some_and(|to| !(-reach..reach).contains(&(4 * (to - *at))))
    });
    far.map(|(line, _)| line.as_str())
}

#[cfg(test)]
mod tests {
    use super::too_far;

    #[test]
    fn a_jump_of_riscv64_has_a_reach() {
        let block = |first: &str, between: usize, last: &str| {
            let mut lines = vec![first.to_owned()];
            lines.extend(vec!["nop".to_owned(); between]);
            lines.push(last.to_owned());
            too_far(&lines).map(str::to_owned)
        };
        let forward = "beqz a0, 20001f";
        assert_eq!(block(forward, 1022, "20001:"), None);
        assert_eq!(block(forward, 1023, "20001:").as_deref(), Some(forward));
        let back = "bne a0, a1, 20001b";
        assert_eq!(block("20001:", 1024, back), None);
        assert_eq!(block("20001:", 1025, back).as_deref(), Some(back));
        assert_eq!(block("j 20001f", 1023, "20001:"), None);
        assert!(block("j 20001f", 1 << 18, "20001:").is_some());
    }
}
