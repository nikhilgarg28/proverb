//! Admission to the compile-time interpreter after specialized erasure.
//! The source checker must already have established permissions, opaque
//! parameters and which declarations have supplied implementations.

use super::{Run, Stop, stuck};
use proverb_erase::{Function, GlobalRef, Operand, Program, Stmt, Type, TypeId, Value};

/// Walk *all* statements in each function, including untaken branches and
/// address-taken functions. The erased program may also contain unrelated
/// runtime functions. Reuse the eraser's exhaustive walk over global indices.
pub(super) fn admit(
    p: &Program,
    entry: usize,
    mut supplied: impl FnMut(usize) -> bool,
) -> Run<Vec<bool>> {
    let mut pending = vec![entry];
    let mut seen = vec![false; p.functions.len()];
    let mut statics = vec![false; p.statics.len()];
    while let Some(index) = pending.pop() {
        let Some(f) = p.functions.get(index) else {
            return stuck("no such function");
        };
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        if f.body.is_none() {
            if !supplied(index) {
                return stuck(format!("no supplied implementation of {}", f.name));
            }
            continue;
        }
        if !f.linkage.is_internal() {
            return stuck(format!("foreign function {}", f.name));
        }
        for statement in &f.statements {
            check(p, f, statement)?;
            statement.try_for_each_global(|global| {
                match global {
                    GlobalRef::Function(i) => pending.push(*i),
                    GlobalRef::Static(i) => {
                        let Some(s) = p.statics.get(*i) else {
                            return stuck("no such static");
                        };
                        if !std::mem::replace(&mut statics[*i], true) {
                            for op in &s.init {
                                if let Operand::Function(g) = op {
                                    pending.push(*g);
                                }
                            }
                        }
                    }
                    GlobalRef::Type(_) | GlobalRef::Struct(_) | GlobalRef::Enum(_) => {}
                }
                Ok::<_, Stop>(())
            })?;
        }
    }
    Ok(seen)
}

/// Exhaustive matches force a decision whenever the eraser grows a new
/// form. Unreachable is a proof-checked terminator and fails if executed.
fn check(p: &Program, f: &Function, statement: &Stmt) -> Run<()> {
    let forbidden = match statement {
        Stmt::Assign(_, v) => match v {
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
        | Stmt::End(_)
        | Stmt::Return(_)
        | Stmt::Abort
        | Stmt::Unreachable => return Ok(()),
        Stmt::CaseMove(..) => "caseMove",
        Stmt::CaseShared(..) => "caseShared",
        Stmt::Assert(_) => "assert",
        Stmt::Store(..) => "store",
        Stmt::CopyBytes(..) => "copyBytes",
        Stmt::MoveBytes(..) => "moveBytes",
        Stmt::SetBytes(..) => "setBytes",
        Stmt::SlotRelease(_) => "slotRelease",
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
