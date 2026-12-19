//! Shared backend preparation. This is an invariant check, not a proof checker.
mod entry;
mod foreign;
pub mod native_layout;
pub use entry::{Entry, EntrySource13, Executable, validate_entry_roots};
mod unit;
mod verify;
use proverb_erase::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
pub use unit::view;
pub use unit::{ImageData, Unit, UnitPlan, UnitRequest, image_symbol};
pub use verify::verify;

#[derive(Clone, Debug)]
pub enum Binding {
    AllocU32,
    InitU32,
    ReadU32,
    TakeU32,
    /// `free(p)` from the C library, at any pointee (RFC 0082 `env.birth`).
    Free,
    /// `aligned_alloc(align, size)` from the C library: a fresh block of at
    /// least `size` bytes at a power-of-two `align`; aborts when the
    /// allocator has none (RFC 0082 `env.birth`).
    AlignedAlloc,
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
                ("free", Binding::Free),
                ("aligned_alloc", Binding::AlignedAlloc),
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

/// Publication can assign external names without changing any code or
/// runtime type. Keeping this operation closed preserves linker evidence.
#[derive(Default, PartialEq, Eq)]
pub struct Exports {
    pub functions: Vec<(usize, String)>,
    pub structs: Vec<(usize, String)>,
}

impl Exports {
    pub fn apply(&self, program: &mut Program) -> Result<()> {
        for (slot, name) in &self.functions {
            program
                .functions
                .get_mut(*slot)
                .ok_or("unknown exported function")?
                .linkage = Linkage::Export(name.clone());
        }
        for (slot, name) in &self.structs {
            program
                .structs
                .get_mut(*slot)
                .ok_or("unknown exported struct")?
                .linkage = Linkage::Export(name.clone());
        }
        Ok(())
    }
}

/// An immutable runtime program whose interface has passed validation.
/// A test target owns this between discovery and selection of its roots.
#[derive(Clone)]
pub struct VerifiedProgram {
    // Before any linkage overrides. Never derived from a caller-supplied
    // change list or from the contents of the artifact store.
    source: std::sync::Weak<Program>,
    exports: Option<Arc<Exports>>,
    program: Arc<Program>,
    plans: Arc<unit::Plans>,
}
pub struct Publication {
    pub verified: VerifiedProgram,
    pub retained_checks: usize,
    /// Functions copied to apply linkage overrides, independent of checks.
    pub copied_functions: usize,
}

/// Verification for a sequence of links published without overrides.
/// Keep only the identity of the last successful arena. Readers hold
/// the strong references for exactly as long as they need the image.
#[derive(Default)]
pub struct DirectPublication {
    previous: std::sync::Weak<Program>,
}

impl DirectPublication {
    pub fn publish(
        &mut self,
        revision: &proverb_erase::chapter13::Revision<'_>,
        threads: usize,
    ) -> Result<(Publication, bool)> {
        let ir = revision.ir();
        let source = Arc::downgrade(ir);
        let hit = self.previous.ptr_eq(&source);
        let retained_checks = if hit {
            ir.functions.len()
        } else {
            let patch = revision.patch_since(&self.previous);
            let retained = verify::verify_after(ir, None, patch, threads)?;
            foreign::validate_interface(ir)?;
            self.previous = source.clone();
            retained
        };
        Ok((
            Publication {
                verified: VerifiedProgram {
                    source,
                    exports: None,
                    program: ir.clone(),
                    plans: Default::default(),
                },
                retained_checks,
                copied_functions: 0,
            },
            hit,
        ))
    }
}

impl VerifiedProgram {
    pub fn new(program: Program, threads: usize) -> Result<Self> {
        Self::publish(program.into(), None, threads).map(|(verified, _)| verified)
    }

    /// Validate an immutable candidate and count retained function checks.
    /// A new arena always gets fresh native plans and publication checks.
    pub fn publish(
        program: Arc<Program>,
        previous: Option<&Self>,
        threads: usize,
    ) -> Result<(Self, usize)> {
        Self::validate(program, previous, None, threads)
    }

    /// Consume the last publication so its storage can be reused after
    /// all readers release it. A pinned reader always keeps its old image.
    pub fn publish_revision(
        revision: &proverb_erase::chapter13::Revision<'_>,
        exports: Exports,
        previous: Option<Self>,
        threads: usize,
    ) -> Result<Publication> {
        let ir = revision.ir();
        if exports.functions.is_empty() && exports.structs.is_empty() {
            let (verified, retained_checks) =
                Self::validate(ir.clone(), previous.as_ref(), Some(revision), threads)?;
            return Ok(Publication {
                verified,
                retained_checks,
                copied_functions: 0,
            });
        }
        // The verifier reads no publication names. Preserve the old
        // signatures until the new bodies pass, then release cached plans
        // before testing whether any outstanding request pins the image.
        let patch = previous
            .as_ref()
            .and_then(|old| revision.patch_since(&old.source));
        let retained_checks = verify::verify_after(ir, previous.as_ref(), patch, threads)?;
        let reuse = previous.and_then(|old| {
            let patch = patch?;
            if old.exports.as_deref() != Some(&exports) {
                return None;
            }
            drop(old.plans);
            let mut program = Arc::try_unwrap(old.program).ok()?;
            for &i in &patch.functions {
                program.functions[i].clone_from(&ir.functions[i]);
            }
            for &i in &patch.statics {
                program.statics[i].clone_from(&ir.statics[i]);
            }
            Some((program, patch.functions.len()))
        });
        let (mut program, copied_functions) =
            reuse.unwrap_or_else(|| (ir.as_ref().clone(), ir.functions.len()));
        // A changed bridge body may have restored internal linkage.
        exports.apply(&mut program)?;
        foreign::validate_interface(&program)?;
        Ok(Publication {
            verified: Self {
                source: Arc::downgrade(ir),
                exports: Some(Arc::new(exports)),
                program: Arc::new(program),
                plans: Default::default(),
            },
            retained_checks,
            copied_functions,
        })
    }

    fn validate(
        program: Arc<Program>,
        previous: Option<&Self>,
        revision: Option<&proverb_erase::chapter13::Revision<'_>>,
        threads: usize,
    ) -> Result<(Self, usize)> {
        if let Some(old) = previous.filter(|p| Arc::ptr_eq(&program, &p.program)) {
            return Ok((old.clone(), program.functions.len()));
        }
        let source = Arc::downgrade(revision.map_or(&program, |r| r.ir()));
        let patch = previous.and_then(|old| revision?.patch_since(&old.source));
        let retained = verify::verify_after(&program, previous, patch, threads)?;
        foreign::validate_interface(&program)?;
        Ok((
            Self {
                source,
                exports: None,
                program,
                plans: Default::default(),
            },
            retained,
        ))
    }

    pub fn for_revision(
        revision: &proverb_erase::chapter13::Revision<'_>,
        previous: Option<&Self>,
        threads: usize,
    ) -> Result<Self> {
        Self::validate(revision.ir().clone(), previous, Some(revision), threads)
            .map(|(verified, _)| verified)
    }

    pub fn interface(&self) -> Interface<'_> {
        Interface {
            program: &self.program,
        }
    }
}

/// A proof-only fixture may have declarations with no executable
/// implementation. Keep that case distinct from an invalid selection
/// or a binding whose signature disagrees with the declaration.
#[derive(Debug)]
pub enum PreparationError {
    MissingBinding(String),
    Invalid(String),
}

impl std::fmt::Display for PreparationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingBinding(name) => {
                write!(f, "{name}: no trusted runtime binding was supplied")
            }
            Self::Invalid(message) => f.write_str(message),
        }
    }
}
impl std::error::Error for PreparationError {}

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
        Self::whole_program(program, options).map_err(|e| e.to_string())
    }

    /// Preserve missing binding identities for source diagnostics.
    pub fn whole_program(
        program: &'p Program,
        options: &'p Options,
    ) -> std::result::Result<Self, PreparationError> {
        let interface =
            Interface::new(program, options.threads).map_err(PreparationError::Invalid)?;
        Self::prepare(interface, options, None)
    }

    /// Verify the runtime program before selecting executable roots. Keep
    /// original IDs so different selections can share backend artifacts.
    pub fn for_roots(
        interface: Interface<'p>,
        options: &'p Options,
        roots: &[usize],
    ) -> std::result::Result<Self, PreparationError> {
        Self::prepare(interface, options, Some(roots))
    }

    fn prepare(
        interface: Interface<'p>,
        options: &'p Options,
        roots: Option<&[usize]>,
    ) -> std::result::Result<Self, PreparationError> {
        let program = interface.program();
        let mut called = BTreeSet::new();
        let mut statics = roots.map(|_| BTreeSet::new());
        let selected = if let Some(roots) = roots {
            let mut todo = roots.to_vec();
            let mut selected = BTreeSet::new();
            while let Some(id) = todo.pop() {
                if !selected.insert(id) {
                    continue;
                }
                let function = program.functions.get(id).ok_or_else(|| {
                    PreparationError::Invalid("compiler bug: invalid executable root".into())
                })?;
                references(function, |referenced| match referenced {
                    Reference::Function(id) => {
                        called.insert(id);
                        todo.push(id);
                    }
                    Reference::Static(id) => {
                        // A dictionary stores addresses of methods and drop glue.
                        // Their bodies may themselves reference further tables.
                        if statics.as_mut().unwrap().insert(id) {
                            for operand in &program.statics[id].init {
                                if let Operand::Function(g) = operand {
                                    called.insert(*g);
                                    todo.push(*g);
                                }
                            }
                        }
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
            for data in &program.statics {
                for operand in &data.init {
                    if let Operand::Function(id) = operand {
                        called.insert(*id);
                    }
                }
            }
            None
        };
        // A missing body must not mask a supplied binding with the wrong ABI.
        let mut missing = None;
        for &id in &called {
            let f = &program.functions[id];
            if f.body.is_none() {
                if let Some(binding) = options.bindings.get(&f.name) {
                    validate_binding(program, f, binding).map_err(PreparationError::Invalid)?;
                } else {
                    missing.get_or_insert(&f.name);
                }
            }
        }
        if let Some(name) = missing {
            return Err(PreparationError::MissingBinding(name.clone()));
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

    /// Walk a selected closure directly, without scanning unrelated functions.
    pub fn emitted_functions(&self) -> impl Iterator<Item = usize> + '_ {
        let all = if self.selected.is_none() {
            self.program.functions.len()
        } else {
            0
        };
        (0..all)
            .chain(self.selected.iter().flatten().copied())
            .filter(|&i| self.program.functions[i].body.is_some() || self.called.contains(&i))
    }

    pub fn emits(&self, id: usize) -> bool {
        self.selected.as_ref().is_none_or(|ids| ids.contains(&id))
            && (self.program.functions[id].body.is_some() || self.called.contains(&id))
    }

    /// Like emitted_functions, walk only the selected closure for a focused run.
    fn emitted_statics(&self) -> impl Iterator<Item = usize> + '_ {
        let all = if self.statics.is_none() {
            self.program.statics.len()
        } else {
            0
        };
        (0..all).chain(self.statics.iter().flatten().copied())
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
    for stmt in &function.statements {
        let Ok(()) = stmt.try_for_each_global(|reference| {
            match reference {
                GlobalRef::Function(i) => visit(Reference::Function(*i)),
                GlobalRef::Static(i) => visit(Reference::Static(*i)),
                GlobalRef::Struct(_) | GlobalRef::Enum(_) | GlobalRef::Type(_) => {}
            }
            Ok::<_, std::convert::Infallible>(())
        });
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
    let any_ptr = |t: TypeId| matches!(p.types[t.0], Type::Pointer(_));
    let usize_ = |t: TypeId| p.types[t.0] == p.usize_type();
    let ts: Vec<_> = f.params.iter().map(|a| f.locals[a.local.0].ty).collect();
    let valid = f.params.iter().all(|a| a.mode == Mode::Value)
        && match binding {
            Binding::AllocU32 => ts.is_empty() && ptr(f.result),
            Binding::InitU32 => ts.len() == 2 && ptr(ts[0]) && u32_(ts[1]) && unit(f.result),
            Binding::ReadU32 | Binding::TakeU32 => ts.len() == 1 && ptr(ts[0]) && u32_(f.result),
            Binding::Free => ts.len() == 1 && any_ptr(ts[0]) && unit(f.result),
            Binding::AlignedAlloc => {
                ts.len() == 2 && usize_(ts[0]) && usize_(ts[1]) && any_ptr(f.result)
            }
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
