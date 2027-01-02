//! Admission to the compile-time interpreter after specialized erasure.
//! The source checker must already have established permissions, opaque
//! parameters and which declarations have supplied implementations.

use super::{Run, Stop, stuck};
use proverb_erase::{Function, GlobalRef, Operand, Program, Stmt, Type, TypeId, Value};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Reach {
    pub functions: BTreeSet<usize>,
    pub statics: BTreeSet<usize>,
    pub types: BTreeSet<usize>,
}

/// Walk every branch of direct callees. Only the runtime comparison
/// (no admission policy) follows possible targets of indirect calls.
pub(super) fn admit(
    p: &Program,
    entry: usize,
    mut supplied: Option<&mut dyn FnMut(usize) -> bool>,
) -> Run<Reach> {
    let mut reach = Reach::default();
    let mut addresses = Vec::new();
    let mut indirect = false;
    let mut pending = vec![entry];
    // A program may supply many independent entries. Retaining one
    // dense bitmap per entry would be quadratic even for leaf entries.
    while let Some(index) = pending.pop() {
        let Some(f) = p.functions.get(index) else {
            return stuck("no such function");
        };
        if !reach.functions.insert(index) {
            continue;
        }
        if let Some(allow) = &mut supplied {
            if !f.linkage.is_internal() {
                return stuck(format!("foreign function {}", f.name));
            }
            if f.body.is_none() && !allow(index) {
                return stuck(format!("no supplied implementation of {}", f.name));
            }
        }
        if f.body.is_none() {
            continue;
        }
        for statement in &f.statements {
            if supplied.is_some() {
                check(p, f, statement)?;
            }
            match statement {
                Stmt::Assign(_, Value::Call(g, _)) => pending.push(*g),
                Stmt::Assign(_, Value::CallPtr(..)) => indirect = true,
                _ => {}
            }
            statement.try_for_each_global(|global| {
                match global {
                    GlobalRef::ForeignFn(_) if supplied.is_some() => {
                        return stuck("foreign function");
                    }
                    GlobalRef::Function(i) if supplied.is_none() => addresses.push(*i),
                    GlobalRef::Type(t) => {
                        reach.types.insert(t.0);
                    }
                    GlobalRef::Static(i) => {
                        let mut todo = vec![*i];
                        while let Some(id) = todo.pop() {
                            if !reach.statics.insert(id) {
                                continue;
                            }
                            let Some(s) = p.statics.get(id) else {
                                return stuck("no such static");
                            };
                            if supplied.is_some() && writable(p, s.ty) {
                                return stuck("a writable static");
                            }
                            for op in &s.init {
                                match op {
                                    Operand::Function(g) if supplied.is_none() => {
                                        addresses.push(*g)
                                    }
                                    Operand::SizeOf(t)
                                    | Operand::OffsetOf(t, _)
                                    | Operand::AlignOf(t)
                                    | Operand::SpareOf(t, _)
                                    | Operand::EnumOf(t, _) => {
                                        reach.types.insert(t.0);
                                    }
                                    Operand::ForeignFn(_) if supplied.is_some() => {
                                        return stuck("foreign function");
                                    }
                                    Operand::Address(s) => todo.push(*s),
                                    Operand::Read(_)
                                    | Operand::Function(_)
                                    | Operand::ForeignFn(_)
                                    | Operand::U32(_)
                                    | Operand::Integer { .. }
                                    | Operand::Bool(_)
                                    | Operand::Char(_)
                                    | Operand::Unit => {}
                                }
                            }
                        }
                    }
                    GlobalRef::Function(_)
                    | GlobalRef::ForeignFn(_)
                    | GlobalRef::Struct(_)
                    | GlobalRef::Enum(_) => {}
                }
                Ok::<_, Stop>(())
            })?;
        }
        if indirect {
            pending.append(&mut addresses);
        }
    }
    Ok(reach)
}

/// Exhaustive matches force a decision whenever the eraser grows a new
/// form. Unreachable is a proof-checked terminator and fails if executed.
fn check(p: &Program, f: &Function, statement: &Stmt) -> Run<()> {
    let forbidden = match statement {
        Stmt::Assign(dest, v) => match v {
            Value::Prim(_, _, a, b) if address(p, f, a) || address(p, f, b) => {
                "address arithmetic or comparison"
            }
            Value::Convert(_, o, t) if address(p, f, o) || address_type(&p.types[t.0]) => {
                "address conversion"
            }
            Value::Use(_)
            | Value::Count(..)
            | Value::Prim(..)
            | Value::Not(_)
            | Value::Neg(..)
            | Value::Convert(..)
            | Value::CharConversion(_)
            | Value::FloatBitConversion(_)
            | Value::Call(..)
            | Value::CallPtr(..)
            | Value::Struct(..)
            | Value::Enum(..)
            | Value::Address(_)
            | Value::Array(_)
            | Value::ArrayRepeat(_)
            | Value::Range(..)
            | Value::Len(..) => return Ok(()),
            Value::SliceData(place) => {
                if let Type::Slice(elem) = p.types[p.place_ty(f, place).0]
                    && p.types[p.place_ty(f, dest).0] == Type::Pointer(elem)
                {
                    return Ok(());
                }
                "pointerCast"
            }
            Value::PointerAddress(_) => "pointerAddress",
            Value::AddressPointer(_) => "addressPointer",
            Value::PointerTag(..) => "pointerTag",
            Value::PointerClear(..) => "pointerClear",
            Value::StartThread(..) | Value::JoinThread(_) => "thread",
            Value::Load(_) => "load",
            Value::PointerCast(o, t) if same_pointer(p, f, o, *t) => return Ok(()),
            Value::PointerCast(..) => "pointerCast",
            Value::Offset(..) => "offset",
            Value::Slot(..) => "slot",
            Value::SlotMark => "slotMark",
            Value::TryAlloc(..) => "tryAlloc",
            Value::EmptyPtr => "emptyPtr",
            Value::IsNull(_) => "isNull",
            Value::NullPtr => "nullPtr",
        },
        Stmt::Block(_)
        | Stmt::If(..)
        | Stmt::Case(..)
        | Stmt::CasePlace(..)
        | Stmt::Loop(..)
        | Stmt::Break(_)
        | Stmt::Continue(_)
        | Stmt::Start(_)
        | Stmt::End(_)
        | Stmt::Return(_)
        | Stmt::Abort
        | Stmt::Unreachable => return Ok(()),
        Stmt::CaseMove(..) => "caseMove",
        Stmt::CaseShared(..) => "caseShared",
        Stmt::Assert(_) => "assert",
        Stmt::Asm(_) => "asm",
        Stmt::Store(..) => "store",
        Stmt::CopyBytes(..) => "copyBytes",
        Stmt::MoveBytes(..) => "moveBytes",
        Stmt::SetBytes(..) => "setBytes",
        Stmt::SlotRelease(_) => "slotRelease",
        Stmt::Atomic { .. }
        | Stmt::CompareExchange { .. }
        | Stmt::Fence(_)
        | Stmt::Wait(..)
        | Stmt::Wake { .. } => "atomic",
        Stmt::Free(_) => "free",
    };
    stuck(format!("unsupported compile-time operation {forbidden}"))
}

/// Entering an inline block of bytes casts its address to a byte pointer.
/// For an existing byte pointer that is just the original address. A cast
/// that would change the referent needs a byte-addressed memory model.
pub(super) fn same_pointer(p: &Program, f: &Function, o: &Operand, to: TypeId) -> bool {
    matches!(o, Operand::Read(place)
        if matches!(p.types[to.0], Type::Pointer(_)) && p.place_ty(f, place) == to)
}

fn address_type(t: &Type) -> bool {
    matches!(
        t,
        Type::Pointer(_) | Type::ForeignFn | Type::FnPtr(..) | Type::Slice(_)
    )
}

fn address(p: &Program, f: &Function, o: &Operand) -> bool {
    match o {
        Operand::Address(_) | Operand::Function(_) | Operand::ForeignFn(_) => true,
        Operand::Read(place) => address_type(&p.types[p.place_ty(f, place).0]),
        Operand::SizeOf(_)
        | Operand::OffsetOf(..)
        | Operand::AlignOf(_)
        | Operand::SpareOf(..)
        | Operand::EnumOf(..)
        | Operand::U32(_)
        | Operand::Integer { .. }
        | Operand::Bool(_)
        | Operand::Char(_)
        | Operand::Unit => false,
    }
}

// Program::writes_static with a worklist, so even deeply nested or
// shared types cannot exhaust the stack or repeat work exponentially.
fn writable(p: &Program, t: TypeId) -> bool {
    let mut seen = BTreeSet::new();
    let mut todo = vec![t];
    while let Some(u) = todo.pop() {
        if !seen.insert(u.0) {
            continue;
        }
        match p.types[u.0] {
            Type::Struct(i) => {
                let s = &p.structs[i];
                if s.shared_writes {
                    return true;
                }
                todo.extend(s.fields.iter().map(|f| f.ty));
            }
            Type::Enum(i) => todo.extend(
                p.enums[i]
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().copied()),
            ),
            Type::Array(e, _) | Type::Slice(e) => todo.push(e),
            _ => {}
        }
    }
    false
}
