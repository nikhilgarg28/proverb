use super::*;
use proverb_erase::{AtomicOp, Order};
use std::collections::{HashMap, HashSet};

// The index owns its keys so keeping it cannot pin a previous linked image.
pub(super) type TypeIndex = proverb_core::intern::FxMap<Type, TypeId>;
type Patch<'a> = (&'a chapter13::LinkedPatch, &'a Arc<TypeIndex>);

/// Check runtime types, IDs and structured control flow. This deliberately does
/// not re-prove ownership, initialization, contracts or pointer validity: only
/// checked core may be erased. An error here is a compiler invariant failure.
pub fn verify(p: &Program, threads: usize) -> Result<()> {
    verify_after(p, None, threads).map(|_| ())
}

pub(super) fn verify_after(
    p: &Program,
    patch: Option<Patch<'_>>,
    threads: usize,
) -> Result<(usize, Arc<TypeIndex>)> {
    verify_program(p, threads, false, patch).map_err(|e| format!("invalid runtime IR: {e}"))
}
pub(super) fn verify_unit(unit: &Unit, threads: usize) -> Result<()> {
    verify_program(unit.program(), threads, true, None)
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

/// Whether everything the program publishes is as it was before the patch.
/// Compare only after verification has validated every parameter slot.
pub(super) fn stable_interface(
    patch: &chapter13::LinkedPatch,
    ir: &Program,
    exports: Option<&Exports>,
) -> bool {
    let exported = |i: &usize| exports.is_some_and(|e| e.functions.contains_key(i));
    patch.replaced().all(|(i, old)| {
        let new = &ir.functions[i];
        old.is_some_and(|old| same_import(old, new))
            || !exported(&i)
                && new.linkage.is_internal()
                && old.is_none_or(|old| old.linkage.is_internal())
    }) && ir.structs[patch.before.structs..]
        .iter()
        .all(|d| d.linkage.is_internal())
}

/// The linker promises that whatever refers to a function with another
/// signature is in the patch. Ask every other function and table.
fn covers(patch: &chapter13::LinkedPatch, p: &Program) -> bool {
    let mut moved = vec![false; p.functions.len()];
    for (i, old) in patch.replaced() {
        moved[i] = !old.is_some_and(|old| same_signature(old, &p.functions[i]));
    }
    let mut stale = false;
    for (i, f) in p.functions.iter().enumerate() {
        if patch.functions.binary_search(&i).is_err() {
            references(f, |r| {
                stale |= matches!(
                    r, Reference::Function(id) | Reference::ForeignFn(id) if moved[id]
                );
            });
        }
    }
    for (i, item) in p.statics.iter().enumerate() {
        if patch.statics.binary_search(&i).is_err() {
            stale |= item
                .init
                .iter()
                .any(|o| matches!(o, Operand::Function(id) if moved[*id]));
        }
    }
    !stale
}

/// Check the types from `start` on. `types` has the ones before, which refer
/// to none of these.
fn check_types(
    p: &Program,
    start: chapter13::Extent,
    types: &mut TypeIndex,
    valid_ty: impl Fn(TypeId) -> Result<()>,
) -> Result<()> {
    types.reserve(p.types.len() - start.types);
    for (i, t) in p.types.iter().enumerate().skip(start.types) {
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
    for (s, d) in p.structs.iter().enumerate().skip(start.structs) {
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
    for (e, d) in p.enums.iter().enumerate().skip(start.enums) {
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
    state[..start.types].fill(2);
    let mut work = Vec::new();
    for root in start.types..p.types.len() {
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
                Type::Enum(e) => {
                    let d = &p.enums[e];
                    if let Some(tag) = d.tag {
                        let bits = match p.types.get(tag.0) {
                            Some(Type::U32) => 32,
                            Some(Type::Integer {
                                bits: bits @ (8 | 16 | 32 | 64),
                                ..
                            }) => *bits,
                            _ => return Err(format!("{}: invalid type of a tag", d.name)),
                        };
                        let values: std::collections::HashSet<_> = d.tag_values.iter().collect();
                        if d.untagged
                            || d.tag_values.len() != d.variants.len()
                            || values.len() != d.variants.len()
                            || values.iter().any(|&&v| u128::from(v) >= (1u128 << bits))
                        {
                            return Err(format!("{}: invalid stored enum tags", d.name));
                        }
                    } else if !d.tag_values.is_empty() {
                        return Err(format!("{}: tag values without a tag", d.name));
                    }
                    work.extend(
                        d.variants
                            .iter()
                            .flat_map(|v| &v.fields)
                            .map(|t| (*t, false)),
                    );
                }
                _ => (),
            }
        }
    }
    Ok(())
}

fn differs(s: &Static) -> String {
    format!(
        "{}: static initializer length differs from its type",
        s.name
    )
}

fn verify_program(
    p: &Program,
    threads: usize,
    imports: bool,
    patch: Option<Patch<'_>>,
) -> Result<(usize, Arc<TypeIndex>)> {
    if p.generated_symbols
        .last_key_value()
        .is_some_and(|(&id, _)| id >= p.functions.len())
    {
        return Err("generated symbol without a function".into());
    }
    if p.imported_instances
        .last_key_value()
        .is_some_and(|(&id, _)| id >= p.functions.len())
    {
        return Err("imported instance without a function".into());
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
    // A linker patch only adds types. A full link must check the complete
    // table even if its length matches.
    let start = patch.map_or_else(Default::default, |(change, _)| change.before);
    let (patch, mut types) = match patch {
        Some((change, prior)) => (Some(change), prior.clone()),
        None => Default::default(),
    };
    if patch.is_none() || start != chapter13::Extent::of(p) {
        check_types(p, start, Arc::make_mut(&mut types), valid_ty)?;
    }
    // Static method tables and calls both refer to parameter slots. Check
    // every new signature before looking up addresses.
    let slots = patch.map(|change| change.functions.as_slice());
    let functions = slots.map_or(p.functions.len(), <[usize]>::len);
    proverb_work::try_for_each_index(functions, threads, |job| {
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
        if f.linkage == Linkage::Through
            && (f.body.is_some()
                || !parameters(f).next().is_some_and(|(mode, t)| {
                    mode == Mode::Value && p.types[t.0] == Type::ForeignFn
                }))
        {
            return Err(format!("{}: no address to call through", f.name));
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
        Ok(())
    })?;
    // Whatever refers to a function with another signature is in the patch,
    // so the rest of the program needs no second look.
    debug_assert!(patch.is_none_or(|change| covers(change, p)));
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
    let data = patch.map(|change| change.statics.as_slice());
    let statics = data.map_or(p.statics.len(), <[usize]>::len);
    proverb_work::try_for_each_index(statics, threads, |job| {
        let s = &p.statics[data.map_or(job, |ids| ids[job])];
        valid_ty(s.ty)?;
        // Only a unit bound to a verified recipe may import image data.
        if imports {
            if !s.init.is_empty() {
                return Err(format!("{}: image import has an initializer", s.name));
            }
            return Ok(());
        }
        // A static holds closed constants: each scalar in it is a constant or
        // the address of a function or static (a member table of a shared
        // generic body).
        if s.init.iter().any(|o| matches!(o, Operand::Read(_))) {
            return Err(format!(
                "{}: static initializer is not a closed constant",
                s.name
            ));
        }
        let mut rest = (s.init.iter(), s.variants.iter());
        constants.initializer(s, s.ty, &mut rest)?;
        if rest.0.next().is_some() || rest.1.next().is_some() {
            return Err(differs(s));
        }
        Ok(())
    })?;
    // Keep the original diagnostic order.
    proverb_work::try_for_each_index(functions, threads, |job| {
        let id = slots.map_or(job, |ids| ids[job]);
        let f = &p.functions[id];
        Verify {
            p,
            f,
            types: &types,
        }
        .body()
        .map_err(|e| format!("{}: {e}", f.name))
    })?;
    Ok((p.functions.len() - functions, types))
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
                Proj::Tag => return Err("a place in a tag".into()),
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
            Operand::ForeignFn(id) => {
                let f = self.p.functions.get(id);
                let f = f.ok_or_else(|| format!("unknown function {id}"))?;
                if f.body.is_some() && f.linkage.is_internal() || f.through().is_some() {
                    return Err(format!("{}: foreign code cannot call it", f.name));
                }
                self.ty(Type::ForeignFn)
            }
            Operand::Address(_) => Err("the address of a static outside a static".into()),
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
            Operand::OffsetOf(t, i) => {
                let Some(Type::Struct(s)) = self.p.types.get(t.0) else {
                    return Err("an offset outside a struct".into());
                };
                if self
                    .p
                    .structs
                    .get(*s)
                    .and_then(|s| s.fields.get(i))
                    .is_none()
                {
                    return Err(format!("unknown field {i} of struct {s}"));
                }
                self.word()
            }
            Operand::SizeOf(t) | Operand::AlignOf(t) => {
                if t.0 >= self.p.types.len() {
                    return Err(format!("unknown type {}", t.0));
                }
                self.ty(self.p.usize_type())
            }
            Operand::EnumOf(t, i) => {
                // all its words: of the enum, of each variant, of each field
                let words = match self.p.types.get(t.0) {
                    Some(Type::Enum(e))
                        if !self.p.enums[*e].untagged && self.p.tag_bits(*e).is_none() =>
                    {
                        use proverb_erase::{ENUM_HEADER, ENUM_PART, ENUM_RESULT};
                        let variants = self.p.enums[*e].variants.iter();
                        let each = variants.map(|v| ENUM_HEADER + ENUM_PART * v.fields.len());
                        ENUM_RESULT + each.sum::<usize>()
                    }
                    _ => 0,
                };
                if i >= words {
                    return Err(format!("no word {i} of an enum of type {}", t.0));
                }
                self.ty(Type::Integer {
                    bits: 64,
                    signed: false,
                })
            }
            Operand::SpareOf(t, _) => {
                if t.0 >= self.p.types.len() {
                    return Err(format!("unknown type {}", t.0));
                }
                self.ty(Type::Integer {
                    bits: 64,
                    signed: false,
                })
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
    /// Check the part of the static `s` of type `t` against the scalars and
    /// the variants that are left.
    fn initializer(
        &self,
        s: &Static,
        t: TypeId,
        rest: &mut (std::slice::Iter<'_, Operand>, std::slice::Iter<'_, usize>),
    ) -> Result<()> {
        match self.p.types[t.0] {
            Type::Array(t, n) => {
                for _ in 0..n {
                    self.initializer(s, t, rest)?;
                }
            }
            Type::Struct(i) => {
                for f in &self.p.structs[i].fields {
                    self.initializer(s, f.ty, rest)?;
                }
            }
            Type::Enum(i) => {
                let v = *rest.1.next().ok_or_else(|| differs(s))?;
                let v = (self.p.enums[i].variants.get(v))
                    .ok_or_else(|| format!("{}: static initializer has no such variant", s.name))?;
                for t in &v.fields {
                    self.initializer(s, *t, rest)?;
                }
            }
            Type::Slice(element) => {
                let data = self.held_static(s, rest.0.next())?;
                let len = rest.0.next().ok_or_else(|| differs(s))?;
                let whole = match *len {
                    Operand::U32(n) => u128::from(n),
                    Operand::Integer { value, .. } => value.bits(),
                    _ => return Err(differs(s)),
                };
                if !matches!(self.p.types[data.0], Type::Array(t, n)
                    if t == element && u128::from(n) == whole)
                {
                    return Err(format!("{}: a slice is not of its whole static", s.name));
                }
                self.expect(self.operand(len)?, self.ty(self.p.usize_type())?)?;
            }
            _ => {
                let o = rest.0.next().ok_or_else(|| differs(s))?;
                if !matches!(o, Operand::Address(_)) {
                    return self.expect(self.operand(o)?, t);
                }
                let Type::Pointer(target) = self.p.types[t.0] else {
                    return Err(differs(s));
                };
                let held = self.held_static(s, Some(o))?;
                // a member table holds the addresses of others as byte pointers
                let byte = Type::Integer {
                    bits: 8,
                    signed: false,
                };
                if self.p.types[target.0] != byte {
                    self.expect(held, target)?;
                }
            }
        }
        Ok(())
    }
    /// The type of the static whose address `s` holds as `o`. Its bytes never
    /// change.
    fn held_static(&self, s: &Static, o: Option<&Operand>) -> Result<TypeId> {
        let Some(&Operand::Address(id)) = o else {
            return Err(differs(s));
        };
        let t = self.static_ty(id)?;
        if self.p.shared_writes(t) {
            return Err(format!("{}: holds the address of a static mut", s.name));
        }
        Ok(t)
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
                let Type::Array(t, _) = self.p.types[expected.0] else {
                    return Err("repetition assigned to a non-array".into());
                };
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
                    Type::Slice(t) | Type::Pointer(t) => t,
                    _ => return Err("range requires an array, a slice or a pointer".into()),
                };
                if let (Index::Literal(a), Index::Literal(b)) = (lo, hi)
                    && a > b
                {
                    return Err("reversed literal range".into());
                }
                self.ty(Type::Slice(t))
            }
            Value::SliceData(p) => {
                if !matches!(self.p.types[self.place(p)?.0], Type::Slice(_)) {
                    return Err("slice data requires a descriptor".into());
                }
                if !matches!(self.p.types.get(expected.0), Some(Type::Pointer(_))) {
                    return Err("slice data requires a pointer destination".into());
                }
                Ok(expected)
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
            Value::PointerAddress(o) => {
                self.pointer(o)?;
                self.word()
            }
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
            Value::StartThread(run, arg) => {
                if !matches!(run, Operand::Read(_)) {
                    return Err("a thread runs a function pointer that a place holds".into());
                }
                let Type::FnPtr(params, result) = &self.p.types[self.operand(run)?.0] else {
                    return Err("a thread runs a function pointer".into());
                };
                let [(Mode::Value, param)] = params[..] else {
                    return Err("a thread's function takes one value".into());
                };
                if !self.p.holds_one_pointer(param) || !self.p.holds_one_pointer(*result) {
                    return Err("a thread's function takes and gives one pointer".into());
                }
                self.pointer(arg)
            }
            Value::JoinThread(thread) => self.pointer(thread),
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
            Value::PointerTag(base, bytes)
            | Value::PointerClear(base, bytes)
            | Value::Offset(base, bytes) => {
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
                Arg::Moved(p) => (Mode::Value, self.place(p)?),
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
    /// The type at the place of an atomic step, on which the target has such
    /// a step.
    fn atomic_place(&self, at: &Place, op: AtomicOp) -> Result<TypeId> {
        use AtomicOp as A;
        self.writable(at)?;
        let ty = self.place(at)?;
        let fits = match self.p.types[ty.0] {
            Type::U32 => op != A::Fence,
            Type::Integer { bits, .. } => op != A::Fence && bits <= 64,
            Type::Bool => matches!(
                op,
                A::Load | A::Store | A::Swap | A::CompareExchange | A::And | A::Or | A::Xor
            ),
            Type::Pointer(_) => {
                matches!(op, A::Load | A::Store | A::Swap | A::CompareExchange)
            }
            _ => false,
        };
        if !fits {
            return Err("an atomic step on a value of this type".into());
        }
        Ok(ty)
    }
    fn writable(&self, p: &Place) -> Result<()> {
        match p.root {
            Root::Static(i)
                if !p.path.contains(&Proj::Deref) && !self.p.writes_static(&self.p.statics[i]) =>
            {
                Err("static storage is read-only".into())
            }
            _ => Ok(()),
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
                    Stmt::Start(l) | Stmt::End(l) => {
                        self.local(*l)?;
                    }
                    Stmt::Assert(o) => self.expect(self.operand(o)?, self.ty(Type::Bool)?)?,
                    Stmt::Store(l, o) => self.expect(self.operand(o)?, self.pointee(*l)?)?,
                    Stmt::Free(o) => {
                        self.pointer(o)?;
                    }
                    Stmt::Wait(at, old) => {
                        self.pointer(at)?;
                        self.expect(self.operand(old)?, self.ty(Type::U32)?)?;
                    }
                    Stmt::Wake { at, .. } => {
                        self.pointer(at)?;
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
                    Stmt::Atomic {
                        op,
                        order,
                        old,
                        at,
                        value,
                    } => {
                        let ty = self.atomic_place(at, *op)?;
                        if !step_order(*op, *order) {
                            return Err("an atomic step has no such order".into());
                        }
                        if old.is_some() == (*op == AtomicOp::Store)
                            || value.is_some() == (*op == AtomicOp::Load)
                        {
                            return Err("an atomic step with the wrong operands".into());
                        }
                        if let Some(old) = old {
                            self.writable(old)?;
                            self.expect(self.place(old)?, ty)?;
                        }
                        if let Some(value) = value {
                            self.expect(self.operand(value)?, ty)?;
                        }
                    }
                    Stmt::CompareExchange {
                        failed,
                        done,
                        old,
                        at,
                        expected,
                        new,
                        ..
                    } => {
                        let ty = self.atomic_place(at, AtomicOp::CompareExchange)?;
                        if !step_order(AtomicOp::Load, *failed) {
                            return Err("an atomic step has no such order".into());
                        }
                        self.writable(done)?;
                        self.expect(self.place(done)?, self.ty(Type::Bool)?)?;
                        self.writable(old)?;
                        self.expect(self.place(old)?, ty)?;
                        self.expect(self.operand(expected)?, ty)?;
                        self.expect(self.operand(new)?, ty)?;
                    }
                    Stmt::Fence(order) => {
                        if *order == Order::Relaxed {
                            return Err("a fence without an order".into());
                        }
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
        self.lifetimes()
    }

    /// A local with a `Start` is used only between its `Start` and its
    /// `End` on every path: a path that leaves without an `End` is fine,
    /// and a `Start` in a loop starts the local again in each round. The
    /// state of a local is the set of statuses it may have at a point:
    /// not yet started, live, or ended. A use is sound only when the
    /// local is live on every path reaching it. Locals with no `Start`
    /// (parameters, case bindings, temporaries) are not checked here.
    fn lifetimes(&self) -> Result<()> {
        let Some(root) = self.f.body else {
            return Ok(());
        };
        let mut tracked = HashSet::new();
        for s in &self.f.statements {
            if let Stmt::Start(l) = s {
                tracked.insert(*l);
            }
        }
        if tracked.is_empty() {
            return Ok(());
        }
        let initial = tracked.iter().map(|&l| (l, NOT_STARTED)).collect();
        self.walk_lifetime(root, initial, &tracked)?;
        Ok(())
    }

    fn walk_lifetime(
        &self,
        id: StmtId,
        state: LifetimeState,
        tracked: &HashSet<LocalId>,
    ) -> Result<LifetimeOut> {
        let s = &self.f.statements[id.0];
        match s {
            Stmt::Block(ss) => {
                let mut out = LifetimeOut::default();
                let mut state = state;
                for &child in ss {
                    let mut child_out = self.walk_lifetime(child, state.clone(), tracked)?;
                    out.merge_exits({
                        let mut exits = LifetimeOut::default();
                        std::mem::swap(&mut exits.exits, &mut child_out.exits);
                        exits
                    });
                    match child_out.fall {
                        Some(next) => state = next,
                        None => return Ok(out),
                    }
                }
                out.fall = Some(state);
                Ok(out)
            }
            Stmt::If(_, a, b) => {
                self.check_lifetime_uses(id, s, &state, tracked)?;
                let mut out = self.walk_lifetime(*a, state.clone(), tracked)?;
                out.merge(self.walk_lifetime(*b, state, tracked)?);
                Ok(out)
            }
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseMove(_, arms)
            | Stmt::CaseShared(_, arms) => {
                self.check_lifetime_uses(id, s, &state, tracked)?;
                let mut out = LifetimeOut::default();
                for arm in arms {
                    out.merge(self.walk_lifetime(arm.body, state.clone(), tracked)?);
                }
                Ok(out)
            }
            Stmt::Loop(label, body) => {
                // The body runs until a `break`; fall-through and
                // `continue` go back to the head. Iterate the head state
                // until the back edges add nothing new.
                let mut entry = state;
                let mut out = self.walk_lifetime(*body, entry.clone(), tracked)?;
                loop {
                    let mut back = out.fall.clone();
                    for (l, cont, st) in &out.exits {
                        if *l == *label && !cont {
                            back = join_lifetime(back, Some(st.clone()));
                        }
                    }
                    let Some(back) = back else { break };
                    let joined = join_lifetime(Some(entry.clone()), Some(back));
                    if joined == Some(entry) {
                        break;
                    }
                    entry = joined.unwrap();
                    out = self.walk_lifetime(*body, entry.clone(), tracked)?;
                }
                let mut exits = LifetimeOut::default();
                let mut fall = None;
                for (l, cont, st) in out.exits {
                    if l == *label && !cont {
                        // A `break` of this loop: the way out.
                        fall = join_lifetime(fall, Some(st));
                    } else {
                        exits.exits.push((l, cont, st));
                    }
                }
                exits.fall = fall;
                Ok(exits)
            }
            Stmt::Start(l) => {
                let mut state = state;
                if tracked.contains(l) {
                    state.insert(*l, LIVE);
                }
                Ok(LifetimeOut {
                    fall: Some(state),
                    exits: vec![],
                })
            }
            Stmt::End(l) => {
                let mut state = state;
                if tracked.contains(l) {
                    state.insert(*l, ENDED);
                }
                Ok(LifetimeOut {
                    fall: Some(state),
                    exits: vec![],
                })
            }
            Stmt::Break(l) => Ok(LifetimeOut {
                fall: None,
                exits: vec![(*l, true, state)],
            }),
            Stmt::Continue(l) => Ok(LifetimeOut {
                fall: None,
                exits: vec![(*l, false, state)],
            }),
            Stmt::Return(_) | Stmt::Unreachable | Stmt::Abort => {
                self.check_lifetime_uses(id, s, &state, tracked)?;
                Ok(LifetimeOut {
                    fall: None,
                    exits: vec![],
                })
            }
            _ => {
                self.check_lifetime_uses(id, s, &state, tracked)?;
                Ok(LifetimeOut {
                    fall: Some(state),
                    exits: vec![],
                })
            }
        }
    }

    fn check_lifetime_uses(
        &self,
        id: StmtId,
        s: &Stmt,
        state: &LifetimeState,
        tracked: &HashSet<LocalId>,
    ) -> Result<()> {
        for l in lifetime_uses(s) {
            if tracked.contains(&l) && state.get(&l).copied().unwrap_or(NOT_STARTED) != LIVE {
                return Err(format!(
                    "statement {}: local {} is used before its Start or after its End",
                    id.0, l.0
                ));
            }
        }
        Ok(())
    }
}

/// The possible statuses of a marked local at a point.
type LifetimeState = HashMap<LocalId, u8>;
const NOT_STARTED: u8 = 1;
const LIVE: u8 = 2;
const ENDED: u8 = 4;

/// What a statement does to control flow: the state on falling through,
/// and the states of each `break` (first) and `continue` it may jump with.
#[derive(Default)]
struct LifetimeOut {
    fall: Option<LifetimeState>,
    exits: Vec<(usize, bool, LifetimeState)>,
}

impl LifetimeOut {
    fn merge(&mut self, other: Self) {
        let mut other = other;
        self.fall = join_lifetime(self.fall.take(), std::mem::take(&mut other.fall));
        self.merge_exits(other);
    }
    fn merge_exits(&mut self, other: Self) {
        for (label, is_break, state) in other.exits {
            match self
                .exits
                .iter_mut()
                .find(|(l, b, _)| *l == label && *b == is_break)
            {
                Some((_, _, existing)) => {
                    *existing = join_lifetime(Some(std::mem::take(existing)), Some(state)).unwrap();
                }
                None => self.exits.push((label, is_break, state)),
            }
        }
    }
}

fn join_lifetime(a: Option<LifetimeState>, b: Option<LifetimeState>) -> Option<LifetimeState> {
    match (a, b) {
        (None, b) => b,
        (a, None) => a,
        (Some(mut a), Some(b)) => {
            for (l, bits) in b {
                *a.entry(l).or_insert(0) |= bits;
            }
            Some(a)
        }
    }
}

fn lifetime_uses(s: &Stmt) -> Vec<LocalId> {
    let mut out = vec![];
    match s {
        Stmt::Assign(p, v) => {
            place_uses(p, &mut out);
            value_uses(v, &mut out);
        }
        Stmt::If(o, ..)
        | Stmt::Case(o, _)
        | Stmt::Return(o)
        | Stmt::Assert(o)
        | Stmt::Free(o)
        | Stmt::SlotRelease(o)
        | Stmt::Wake { at: o, .. } => operand_uses(o, &mut out),
        Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
            place_uses(p, &mut out)
        }
        Stmt::Wait(at, old) => {
            operand_uses(at, &mut out);
            operand_uses(old, &mut out);
        }
        Stmt::CopyBytes(a, b, n) | Stmt::MoveBytes(a, b, n) | Stmt::SetBytes(a, b, n) => {
            for o in [a, b, n] {
                operand_uses(o, &mut out);
            }
        }
        Stmt::Atomic { old, at, value, .. } => {
            if let Some(old) = old {
                place_uses(old, &mut out);
            }
            place_uses(at, &mut out);
            if let Some(value) = value {
                operand_uses(value, &mut out);
            }
        }
        Stmt::CompareExchange {
            done,
            old,
            at,
            expected,
            new,
            ..
        } => {
            for p in [done, old, at] {
                place_uses(p, &mut out);
            }
            operand_uses(expected, &mut out);
            operand_uses(new, &mut out);
        }
        Stmt::Store(l, o) => {
            out.push(*l);
            operand_uses(o, &mut out);
        }
        _ => {}
    }
    out
}

fn place_uses(p: &Place, out: &mut Vec<LocalId>) {
    if let Root::Local(l) = p.root {
        out.push(l);
    }
    for proj in &p.path {
        if let Proj::Element(i) = proj {
            index_uses(i, out);
        }
    }
}

fn index_uses(i: &Index, out: &mut Vec<LocalId>) {
    match i {
        Index::Local(l) | Index::Deref(l) => out.push(*l),
        Index::Literal(_) => {}
    }
}

fn operand_uses(o: &Operand, out: &mut Vec<LocalId>) {
    if let Operand::Read(p) = o {
        place_uses(p, out);
    }
}

fn arg_uses(a: &Arg, out: &mut Vec<LocalId>) {
    match a {
        Arg::Value(o) => operand_uses(o, out),
        Arg::Moved(p) | Arg::Shared(p) | Arg::Mutable(p) => place_uses(p, out),
    }
}

fn value_uses(v: &Value, out: &mut Vec<LocalId>) {
    match v {
        Value::Use(o)
        | Value::Count(_, o)
        | Value::Not(o)
        | Value::Neg(_, o)
        | Value::Convert(_, o, _)
        | Value::CharConversion(o)
        | Value::FloatBitConversion(o)
        | Value::PointerCast(o, _)
        | Value::PointerAddress(o)
        | Value::IsNull(o)
        | Value::JoinThread(o)
        | Value::ArrayRepeat(o)
        | Value::AddressPointer(o) => operand_uses(o, out),
        Value::Prim(_, _, a, b)
        | Value::PointerTag(a, b)
        | Value::PointerClear(a, b)
        | Value::Offset(a, b)
        | Value::Slot(a, b)
        | Value::TryAlloc(a, b)
        | Value::StartThread(a, b) => {
            operand_uses(a, out);
            operand_uses(b, out);
        }
        Value::Call(_, args) => {
            for a in args {
                arg_uses(a, out);
            }
        }
        Value::CallPtr(o, args) => {
            operand_uses(o, out);
            for a in args {
                arg_uses(a, out);
            }
        }
        Value::Struct(_, os) | Value::Enum(_, _, os) | Value::Array(os) => {
            for o in os {
                operand_uses(o, out);
            }
        }
        Value::Address(p) => place_uses(p, out),
        Value::Load(l) => out.push(*l),
        Value::Range(p, a, b) => {
            place_uses(p, out);
            index_uses(a, out);
            index_uses(b, out);
        }
        Value::Len(p, _) | Value::SliceData(p) => place_uses(p, out),
        Value::SlotMark | Value::EmptyPtr | Value::NullPtr => {}
    }
}

/// Whether an atomic step has an order: a load leaves nothing, and a store
/// takes nothing.
fn step_order(op: AtomicOp, order: Order) -> bool {
    match op {
        AtomicOp::Load => !matches!(order, Order::Release | Order::AcqRel),
        AtomicOp::Store => !matches!(order, Order::Acquire | Order::AcqRel),
        _ => true,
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
