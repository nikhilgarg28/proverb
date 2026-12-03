//! Shared backend preparation. This is an invariant check, not a proof checker.
mod entry;
mod foreign;
pub mod native_layout;
pub use entry::{Entry, EntrySource, Executable};
mod verify;
use proverb_erase::*;
use std::collections::{BTreeMap, BTreeSet};
pub use verify::verify;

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
}
impl<'p> Prepared<'p> {
    pub fn new(program: &'p Program, options: &'p Options) -> Result<Self> {
        Interface::new(program, options.threads)?;
        let mut called = BTreeSet::new();
        let operand = |o: &Operand, called: &mut BTreeSet<usize>| {
            if let Operand::Function(id) = o {
                called.insert(*id);
            }
        };
        for s in program.functions.iter().flat_map(|f| &f.statements) {
            if let Stmt::Assign(_, Value::Call(id, _)) = s {
                called.insert(*id);
            }
            match s {
                Stmt::Assign(_, Value::Call(_, args) | Value::CallPtr(_, args)) => {
                    for a in args {
                        if let Arg::Value(o) = a {
                            operand(o, &mut called);
                        }
                    }
                    if let Stmt::Assign(_, Value::CallPtr(o, _)) = s {
                        operand(o, &mut called);
                    }
                }
                Stmt::Assign(_, Value::Use(o))
                | Stmt::Return(o)
                | Stmt::Store(_, o)
                | Stmt::Assert(o)
                | Stmt::If(o, ..)
                | Stmt::Case(o, _) => operand(o, &mut called),
                Stmt::Assign(
                    _,
                    Value::Array(os) | Value::Struct(_, os) | Value::Enum(_, _, os),
                ) => {
                    for o in os {
                        operand(o, &mut called);
                    }
                }
                Stmt::Assign(_, Value::Prim(_, a, b)) => {
                    operand(a, &mut called);
                    operand(b, &mut called);
                }
                _ => (),
            }
        }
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
