//! Shared backend preparation. This is an invariant check, not a proof checker.
mod entry;
mod foreign;
pub mod forward;
pub mod native_layout;
pub use entry::{Entry, EntrySource, EntrySource13, Executable};
mod verify;
use proverb_erase::*;
use std::collections::{BTreeMap, BTreeSet};
pub use verify::verify;

/// Statements to emit, in order. For a repeat of a just-constructed
/// nullary union alternative there are no live bytes to copy. Restrict
/// this to adjacent assignments of whole locals in the very same block.
/// In particular never infer emptiness across a call, branch or aliased
/// write. The first assignment is still lowered in its usual place.
pub fn emitted_block<'a>(
    p: &'a Program,
    f: &'a Function,
    ids: &'a [StmtId],
) -> impl Iterator<Item = StmtId> + 'a {
    ids.iter().enumerate().filter_map(move |(i, &id)| {
        if i != 0
            && let Stmt::Assign(dst, Value::ArrayRepeat(Operand::Read(src))) = &f.statements[id.0]
            && dst.as_local().is_some()
            && src.as_local().is_some()
            && let Stmt::Assign(tmp, Value::Enum(e, _, fields)) = &f.statements[ids[i - 1].0]
            && tmp == src
            && fields.is_empty()
            && p.enums[*e].untagged
        {
            return None;
        }
        Some(id)
    })
}

#[derive(Clone, Debug)]
pub enum Binding {
    AllocU32,
    InitU32,
    ReadU32,
    TakeU32,
    FreeU32,
    /// The supplied implementation must satisfy the original core contract.
    External(String),
}
#[derive(Clone, Debug, Default)]
pub struct Options {
    pub bindings: BTreeMap<String, Binding>,
    pub threads: usize,
}
impl Options {
    pub fn model_memory() -> Self {
        Self {
            bindings: [
                ("alloc", Binding::AllocU32),
                ("init", Binding::InitU32),
                ("read", Binding::ReadU32),
                ("take", Binding::TakeU32),
                ("free", Binding::FreeU32),
            ]
            .into_iter()
            .map(|(n, b)| (n.to_string(), b))
            .collect(),
            threads: 0,
        }
    }
}
pub type Result<T> = std::result::Result<T, String>;

/// Verified runtime declarations and publication, without runtime bindings.
#[derive(Clone, Copy)]
pub struct Interface<'p> {
    program: &'p Program,
}
impl<'p> Interface<'p> {
    pub fn new(program: &'p Program, threads: usize) -> Result<Self> {
        verify(program, threads)?;
        foreign::validate_interface(program)?;
        Ok(Self { program })
    }
    pub fn program(&self) -> &'p Program {
        self.program
    }
}

/// Immutable, verified IR and signature-checked runtime bindings. The borrow
/// prevents either from changing between preparation and code generation.
pub struct Prepared<'p> {
    program: &'p Program,
    options: &'p Options,
    called: BTreeSet<usize>,
    selected: Option<BTreeSet<usize>>,
    statics: Option<BTreeSet<usize>>,
}
impl<'p> Prepared<'p> {
    pub fn new(program: &'p Program, options: &'p Options) -> Result<Self> {
        Self::prepare(program, options, None)
    }

    /// Verify the runtime program before selecting executable roots. Keep
    /// original IDs so different selections can share backend artifacts.
    pub fn for_roots(program: &'p Program, options: &'p Options, roots: &[usize]) -> Result<Self> {
        Self::prepare(program, options, Some(roots))
    }

    fn prepare(
        program: &'p Program,
        options: &'p Options,
        roots: Option<&[usize]>,
    ) -> Result<Self> {
        Interface::new(program, options.threads)?;
        let mut called = BTreeSet::new();
        let mut statics = roots.map(|_| BTreeSet::new());
        let selected = if let Some(roots) = roots {
            let mut todo = roots.to_vec();
            let mut selected = BTreeSet::new();
            while let Some(id) = todo.pop() {
                if !selected.insert(id) {
                    continue;
                }
                let function = program
                    .functions
                    .get(id)
                    .ok_or("compiler bug: invalid executable root")?;
                references(function, |referenced| match referenced {
                    Reference::Function(id) => {
                        called.insert(id);
                        todo.push(id);
                    }
                    Reference::Static(id) => {
                        statics
                            .as_mut()
                            .expect("selected roots have a static set")
                            .insert(id);
                    }
                });
            }
            Some(selected)
        } else {
            for function in &program.functions {
                references(function, |referenced| {
                    if let Reference::Function(id) = referenced {
                        called.insert(id);
                    }
                });
            }
            None
        };
        for &id in &called {
            let f = &program.functions[id];
            if f.body.is_none() {
                let binding = options.bindings.get(&f.name).ok_or_else(|| {
                    format!("{}: no trusted runtime binding was supplied", f.name)
                })?;
                validate_binding(program, f, binding)?;
            }
        }
        Ok(Self {
            program,
            options,
            called,
            selected,
            statics,
        })
    }
    pub fn program(&self) -> &'p Program {
        self.program
    }
    pub fn options(&self) -> &'p Options {
        self.options
    }
    pub fn interface(&self) -> Interface<'p> {
        Interface {
            program: self.program,
        }
    }
    pub fn called(&self) -> &BTreeSet<usize> {
        &self.called
    }

    pub fn emits(&self, id: usize) -> bool {
        self.selected.as_ref().is_none_or(|ids| ids.contains(&id))
            && (self.program.functions[id].body.is_some() || self.called.contains(&id))
    }

    pub fn emits_static(&self, id: usize) -> bool {
        self.statics.as_ref().is_none_or(|ids| ids.contains(&id))
    }
}

pub enum Reference {
    Function(usize),
    Static(usize),
}

/// All function addresses, direct calls and statics visible to a runtime body.
/// An indirect call can reach any address retained by this walk.
pub fn references(function: &Function, mut visit: impl FnMut(Reference)) {
    fn place(p: &Place, visit: &mut impl FnMut(Reference)) {
        if let Root::Static(id) = p.root {
            visit(Reference::Static(id));
        }
    }
    fn operand(o: &Operand, visit: &mut impl FnMut(Reference)) {
        match o {
            Operand::Function(id) => visit(Reference::Function(*id)),
            Operand::Read(p) => place(p, visit),
            _ => {}
        }
    }
    fn arguments(args: &[Arg], visit: &mut impl FnMut(Reference)) {
        for argument in args {
            match argument {
                Arg::Value(o) => operand(o, visit),
                Arg::Shared(p) | Arg::Mutable(p) => place(p, visit),
            }
        }
    }
    for stmt in &function.statements {
        match stmt {
            Stmt::Assign(destination, value) => {
                place(destination, &mut visit);
                match value {
                    Value::Call(id, args) => {
                        visit(Reference::Function(*id));
                        arguments(args, &mut visit);
                    }
                    Value::CallPtr(o, args) => {
                        operand(o, &mut visit);
                        arguments(args, &mut visit);
                    }
                    Value::Use(o)
                    | Value::CharConversion(o)
                    | Value::FloatBitConversion(o)
                    | Value::PointerCast(o, _)
                    | Value::Not(o)
                    | Value::Count(_, o)
                    | Value::Neg(_, o)
                    | Value::Convert(_, o, _)
                    | Value::StorageSlot(o)
                    | Value::SlotArray(o)
                    | Value::ArrayRepeat(o) => operand(o, &mut visit),
                    Value::Array(os) | Value::Struct(_, os) | Value::Enum(_, _, os) => {
                        for o in os {
                            operand(o, &mut visit);
                        }
                    }
                    Value::Prim(_, _, a, b) | Value::Offset(a, b) | Value::Slot(a, b) => {
                        operand(a, &mut visit);
                        operand(b, &mut visit);
                    }
                    Value::Address(p) | Value::Range(p, ..) | Value::Len(p, ..) => {
                        place(p, &mut visit);
                    }
                    Value::Load(_) | Value::SlotMark => {}
                }
            }
            Stmt::Return(o)
            | Stmt::SlotRelease(o)
            | Stmt::Store(_, o)
            | Stmt::Assert(o)
            | Stmt::If(o, ..)
            | Stmt::Case(o, _) => operand(o, &mut visit),
            Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                place(p, &mut visit)
            }
            Stmt::CopyBytes(a, b, n) => {
                for o in [a, b, n] {
                    operand(o, &mut visit);
                }
            }
            Stmt::Block(_)
            | Stmt::Unreachable
            | Stmt::Loop(..)
            | Stmt::Break(_)
            | Stmt::Continue(_)
            | Stmt::Abort
            | Stmt::End(_) => {}
        }
    }
}

/// Headers need verified declarations and publication policy, but no runtime
/// implementations: a header may be emitted before bindings are supplied.
pub fn verify_interface(p: &Program) -> Result<()> {
    Interface::new(p, 0).map(|_| ())
}
fn validate_binding(p: &Program, f: &Function, binding: &Binding) -> Result<()> {
    let u32_ = |t: TypeId| p.types[t.0] == Type::U32;
    let unit = |t: TypeId| p.types[t.0] == Type::Unit;
    let ptr = |t: TypeId| matches!(p.types[t.0], Type::Pointer(t) if u32_(t));
    let ts: Vec<_> = f.params.iter().map(|a| f.locals[a.local.0].ty).collect();
    let valid = f.params.iter().all(|a| a.mode == Mode::Value)
        && match binding {
            Binding::AllocU32 => ts.is_empty() && ptr(f.result),
            Binding::InitU32 => ts.len() == 2 && ptr(ts[0]) && u32_(ts[1]) && unit(f.result),
            Binding::ReadU32 | Binding::TakeU32 => ts.len() == 1 && ptr(ts[0]) && u32_(f.result),
            Binding::FreeU32 => ts.len() == 1 && ptr(ts[0]) && unit(f.result),
            Binding::External(_) => true,
        };
    if !valid && !matches!(binding, Binding::External(_)) {
        return Err(format!(
            "{}: trusted binding does not match its erased signature",
            f.name
        ));
    }
    if let Binding::External(symbol) = binding
        && (symbol.starts_with("pv_")
            || symbol.is_empty()
            || !symbol.bytes().enumerate().all(|(i, b)| {
                b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit())
            }))
    {
        return Err(format!(
            "{}: external binding must be a C identifier outside the pv_ namespace",
            f.name
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_repeat_can_skip_only_an_immediately_known_empty_union() {
        let mut p = Program::default();
        p.enums.push(Enum {
            name: "Cell".into(),
            linkage: Linkage::Internal,
            untagged: true,
            variants: vec![
                Variant {
                    name: "None".into(),
                    fields: vec![],
                },
                Variant {
                    name: "Some".into(),
                    fields: vec![TypeId(0)],
                },
            ],
        });
        let place = |n| Place::local(LocalId(n));
        let mut f = Function {
            name: "repeat".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![],
            body: None,
            statements: vec![
                Stmt::Assign(place(0), Value::Enum(0, 0, vec![])),
                Stmt::Assign(place(1), Value::ArrayRepeat(Operand::Read(place(0)))),
                Stmt::Assign(place(0), Value::Enum(0, 1, vec![Operand::U32(1)])),
                Stmt::Assign(place(1), Value::ArrayRepeat(Operand::Read(place(2)))),
            ],
        };
        let pair = [StmtId(0), StmtId(1)];
        assert_eq!(
            emitted_block(&p, &f, &pair).collect::<Vec<_>>(),
            [StmtId(0)]
        );
        let changed = [StmtId(0), StmtId(2), StmtId(1)];
        assert_eq!(emitted_block(&p, &f, &changed).count(), 3);
        assert_eq!(emitted_block(&p, &f, &[StmtId(0), StmtId(3)]).count(), 2);
        p.enums[0].untagged = false;
        assert_eq!(emitted_block(&p, &f, &pair).count(), 2);
        p.enums[0].untagged = true;
        f.statements[0] = Stmt::Assign(place(0), Value::Enum(0, 1, vec![Operand::U32(2)]));
        assert_eq!(emitted_block(&p, &f, &pair).count(), 2);
    }
}
