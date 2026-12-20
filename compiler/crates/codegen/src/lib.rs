//! Shared backend preparation. This is an invariant check, not a proof checker.
mod entry;
mod foreign;
pub mod native_layout;
pub mod optimize;
pub mod packed;
pub use entry::{Entry, EntrySource13, Executable, validate_entry_roots};
mod unit;
mod verify;
use proverb_erase::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock};
pub use unit::{
    ImageData, ImageDataKey, ImageDefinition, Unit, UnitCatalog, UnitPlan, UnitRequest,
    image_symbol,
};
pub use verify::verify;

/// Recognize only a complete, effect-free wrapper. Match the verified body
/// rather than a library name. Any additional statement (including a check),
/// projection, reference parameter or change of operand order keeps the call.
pub fn wrapping_op(f: &Function) -> Option<Op> {
    if !f.linkage.is_internal() {
        return None;
    }
    let [
        Param {
            local: x,
            mode: Mode::Value,
        },
        Param {
            local: y,
            mode: Mode::Value,
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let Stmt::Block(block) = &f.statements[f.body?.0] else {
        return None;
    };
    let [assign, ret] = block.as_slice() else {
        return None;
    };
    let Stmt::Assign(
        dst,
        proverb_erase::Value::Prim(
            op @ (Op::Add | Op::Sub | Op::Mul),
            Overflow::Wrapping,
            Operand::Read(a),
            Operand::Read(b),
        ),
    ) = &f.statements[assign.0]
    else {
        return None;
    };
    let Stmt::Return(Operand::Read(result)) = &f.statements[ret.0] else {
        return None;
    };
    (dst.as_local().is_some()
        && dst == result
        && a.as_local() == Some(*x)
        && b.as_local() == Some(*y))
    .then_some(*op)
}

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
    index: Option<&'p SelectionIndex>,
}
impl<'p> Interface<'p> {
    pub fn new(program: &'p Program, threads: usize) -> Result<Self> {
        verify(program, threads)?;
        foreign::validate_interface(program)?;
        Ok(Self {
            program,
            index: None,
        })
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

/// A type table validated against the linker's original image. Publication
/// overrides change names only. Keep the exact predecessor identity without
/// extending the lifetime of an arena that the linker can update in place.
#[derive(Clone)]
struct CheckedTypes {
    source: std::sync::Weak<Program>,
    index: Arc<verify::TypeIndex>,
}

impl CheckedTypes {
    fn patch<'a>(
        &self,
        revision: &'a chapter13::Revision<'_>,
    ) -> Option<(&'a chapter13::LinkedPatch, &Arc<verify::TypeIndex>)> {
        Some((revision.patch_since(&self.source)?, &self.index))
    }
}

/// An immutable runtime program whose interface has passed validation.
/// A test target owns this between discovery and selection of its roots.
#[derive(Clone)]
pub struct VerifiedProgram {
    types: CheckedTypes,
    exports: Option<Arc<Exports>>,
    program: Arc<Program>,
    plans: Arc<unit::Plans>,
}
pub struct Publication {
    pub verified: VerifiedProgram,
    pub retained_checks: usize,
    /// The verified type namespace survived publication unchanged.
    pub reused_types: bool,
    /// Exact publication names, data types and callable interfaces matched.
    pub reused_foreign: bool,
    /// Functions copied to apply linkage overrides, independent of checks.
    pub copied_functions: usize,
}

/// Verification for a sequence of links published without overrides.
/// Keep its type index and a weak source identity. Readers hold
/// the strong references for exactly as long as they need the image.
#[derive(Default)]
pub struct DirectPublication {
    previous: Option<CheckedTypes>,
}

impl DirectPublication {
    pub fn publish(
        &mut self,
        revision: &proverb_erase::chapter13::Revision<'_>,
        threads: usize,
    ) -> Result<(Publication, bool)> {
        let ir = revision.ir();
        let source = Arc::downgrade(ir);
        let prior = self.previous.as_ref();
        let hit = prior.filter(|old| old.source.ptr_eq(&source));
        let (types, retained_checks, reused_types, reused_foreign) = if let Some(old) = hit {
            (old.clone(), ir.functions.len(), true, true)
        } else {
            let patch = prior.and_then(|old| old.patch(revision));
            let previous = prior.and_then(|old| revision.relinked_since(&old.source));
            let (retained, index) = verify::verify_after(ir, previous, patch, threads)?;
            let stable = patch.is_some_and(|(delta, _)| verify::stable_imports(delta, ir));
            if !stable {
                foreign::validate_interface(ir)?;
            }
            (
                CheckedTypes { source, index },
                retained,
                patch.is_some(),
                stable,
            )
        };
        let hit = hit.is_some();
        self.previous = Some(types.clone());
        Ok((
            Publication {
                verified: VerifiedProgram {
                    types,
                    exports: None,
                    program: ir.clone(),
                    plans: Default::default(),
                },
                retained_checks,
                reused_types,
                reused_foreign,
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
    /// Without evidence from the linker a new arena gets fresh native plans.
    pub fn publish(
        program: Arc<Program>,
        previous: Option<&Self>,
        threads: usize,
    ) -> Result<(Self, usize)> {
        Self::validate(program, previous, None, threads).map(|p| (p.verified, p.retained_checks))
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
            return Self::validate(ir.clone(), previous.as_ref(), Some(revision), threads);
        }
        // The verifier reads no publication names. Preserve the old
        // signatures until the new bodies pass, then release cached plans
        // before testing whether any outstanding request pins the image.
        let patch = previous.as_ref().and_then(|old| old.types.patch(revision));
        let (retained_checks, index) = verify::verify_after(
            ir,
            previous.as_ref().map(|v| v.program.as_ref()),
            patch,
            threads,
        )?;
        let patch = patch.map(|(delta, _)| delta);
        let (reuse, plans, reused_foreign) = match (previous, patch) {
            (Some(old), Some(delta)) if old.exports.as_deref() == Some(&exports) => {
                let stable = verify::stable_imports(delta, ir);
                let plans = if stable {
                    old.plans.after_patch(delta, ir)
                } else {
                    drop(old.plans);
                    unit::Plans::default()
                };
                let reuse = Arc::try_unwrap(old.program).ok().map(|mut program| {
                    for &i in &delta.functions {
                        program.functions[i].clone_from(&ir.functions[i]);
                    }
                    for &i in &delta.statics {
                        program.statics[i].clone_from(&ir.statics[i]);
                    }
                    (program, delta.functions.len())
                });
                (reuse, plans, stable)
            }
            _ => (None, unit::Plans::default(), false),
        };
        let (mut program, copied_functions) =
            reuse.unwrap_or_else(|| (ir.as_ref().clone(), ir.functions.len()));
        // A changed bridge body may have restored internal linkage.
        exports.apply(&mut program)?;
        // A new export mapping can change C eligibility or collide with
        // another name even if no body changed. Only matching overrides
        // and an unchanged import projection preserve the entire check.
        if !reused_foreign {
            foreign::validate_interface(&program)?;
        }
        Ok(Publication {
            reused_foreign,
            verified: Self {
                types: CheckedTypes {
                    source: Arc::downgrade(ir),
                    index,
                },
                exports: Some(Arc::new(exports)),
                program: Arc::new(program),
                plans: Arc::new(plans),
            },
            retained_checks,
            reused_types: patch.is_some(),
            copied_functions,
        })
    }

    fn validate(
        program: Arc<Program>,
        previous: Option<&Self>,
        revision: Option<&proverb_erase::chapter13::Revision<'_>>,
        threads: usize,
    ) -> Result<Publication> {
        if let Some(old) = previous.filter(|p| Arc::ptr_eq(&program, &p.program)) {
            return Ok(Publication {
                verified: old.clone(),
                retained_checks: program.functions.len(),
                reused_types: true,
                reused_foreign: true,
                copied_functions: 0,
            });
        }
        let source = Arc::downgrade(revision.map_or(&program, |r| r.ir()));
        let patch = previous.and_then(|old| old.types.patch(revision?));
        let (retained, index) = verify::verify_after(
            &program,
            previous.map(|v| v.program.as_ref()),
            patch,
            threads,
        )?;
        let patch = patch.map(|(delta, _)| delta);
        let (plans, reused_foreign) = match (previous, patch) {
            (Some(old), Some(delta))
                if old.exports.is_none() && verify::stable_imports(delta, &program) =>
            {
                (old.plans.clone().after_patch(delta, &program), true)
            }
            _ => (unit::Plans::default(), false),
        };
        if !reused_foreign {
            foreign::validate_interface(&program)?;
        }
        Ok(Publication {
            reused_foreign,
            verified: Self {
                types: CheckedTypes { source, index },
                exports: None,
                program,
                plans: Arc::new(plans),
            },
            retained_checks: retained,
            reused_types: patch.is_some(),
            copied_functions: 0,
        })
    }

    pub fn for_revision(
        revision: &proverb_erase::chapter13::Revision<'_>,
        previous: Option<&Self>,
        threads: usize,
    ) -> Result<Self> {
        Self::validate(revision.ir().clone(), previous, Some(revision), threads).map(|p| p.verified)
    }

    /// Exported function slots in program order, shared across selections.
    pub fn exported_functions(&self) -> impl Iterator<Item = (usize, &str)> {
        let functions = &self.program.functions;
        let exports = self.plans.index.exports.get_or_init(|| {
            functions
                .iter()
                .enumerate()
                .filter_map(|(i, f)| matches!(f.linkage, Linkage::Export(_)).then_some(i))
                .collect()
        });
        exports.iter().map(|&i| {
            let Linkage::Export(name) = &functions[i].linkage else {
                unreachable!("verified export index")
            };
            (i, name.as_str())
        })
    }

    pub fn interface(&self) -> Interface<'_> {
        Interface {
            program: &self.program,
            index: Some(&self.plans.index),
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

/// One recent focused selection per verified image. Never retain bindings
/// or an arena here. A different root list replaces only the cached handle.
#[derive(Default)]
struct SelectionIndex {
    bytecode: OnceLock<packed::Cache>,
    optimizations: OnceLock<optimize::Cache>,
    exports: OnceLock<Arc<[usize]>>,
    last: Mutex<Option<Arc<Selection>>>,
}

impl SelectionIndex {
    // Called only after checking the publication overrides and all edited
    // import signatures. A patch leaves dense function and data IDs fixed.
    fn after_patch(&self, patch: &chapter13::LinkedPatch, ir: &Program) -> Self {
        if patch.replaced().count() != patch.functions.len() {
            return Self::default();
        }
        let last = self
            .last
            .lock()
            .expect("selection")
            .clone()
            .filter(|selection| {
                let (Some(selected), Some(statics)) = (&selection.selected, &selection.statics)
                else {
                    return false;
                };
                if patch.statics.iter().any(|i| statics.contains(i)) {
                    return false;
                }
                // The previous closure remains exact by induction on its paths
                // if each reachable edited body still has the same outgoing edges.
                patch.replaced().all(|(i, old)| {
                    !selected.contains(&i) || same_references(old, &ir.functions[i])
                })
            });
        Self {
            bytecode: self
                .bytecode
                .get()
                .map(|c| OnceLock::from(c.after_patch(&patch.functions)))
                .unwrap_or_default(),
            optimizations: self
                .optimizations
                .get()
                .map(|c| OnceLock::from(c.after_patch(&patch.functions)))
                .unwrap_or_default(),
            exports: self.exports.clone(),
            last: Mutex::new(last),
        }
    }
}

fn same_references(old: &Function, new: &Function) -> bool {
    let mut prior = Vec::new();
    references(old, |r| prior.push(r));
    let mut prior = prior.into_iter();
    let mut same = true;
    references(new, |r| same &= prior.next() == Some(r));
    same && prior.next().is_none()
}

struct Selection {
    roots: Option<Box<[usize]>>,
    called: BTreeSet<usize>,
    // same_import preserves whether each function has a body.
    declarations: Box<[usize]>,
    selected: Option<BTreeSet<usize>>,
    statics: Option<BTreeSet<usize>>,
}

impl Selection {
    fn build(
        program: &Program,
        roots: Option<&[usize]>,
    ) -> std::result::Result<Self, PreparationError> {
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
        Ok(Self {
            roots: roots.map(Into::into),
            declarations: called
                .iter()
                .copied()
                .filter(|&id| program.functions[id].body.is_none())
                .collect(),
            called,
            selected,
            statics,
        })
    }
}

/// Immutable, verified IR and signature-checked runtime bindings. The borrow
/// prevents either from changing between preparation and code generation.
pub struct Prepared<'p> {
    interface: Interface<'p>,
    options: &'p Options,
    selection: Arc<Selection>,
    reused: bool,
    scalar_fusion: bool,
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

    /// Narrow a backend's root set without losing its optimization policy.
    pub fn select_roots(&self, roots: &[usize]) -> std::result::Result<Self, PreparationError> {
        Ok(Self::for_roots(self.interface, self.options, roots)?
            .with_scalar_fusion(self.scalar_fusion))
    }

    fn prepare(
        interface: Interface<'p>,
        options: &'p Options,
        roots: Option<&[usize]>,
    ) -> std::result::Result<Self, PreparationError> {
        let program = interface.program();
        let cache = interface.index.filter(|_| roots.is_some());
        let prior = cache
            .and_then(|index| index.last.lock().expect("selection").clone())
            .filter(|s| s.roots.as_deref() == roots);
        let reused = prior.is_some();
        let selection = match prior {
            Some(hit) => hit,
            None => {
                let fresh = Arc::new(Selection::build(program, roots)?);
                if let Some(index) = cache {
                    *index.last.lock().expect("selection") = Some(fresh.clone());
                }
                fresh
            }
        };
        // A missing body must not mask a supplied binding with the wrong ABI.
        let mut missing = None;
        for &id in &selection.declarations {
            let f = &program.functions[id];
            if let Some(binding) = options.bindings.get(&f.name) {
                validate_binding(program, f, binding).map_err(PreparationError::Invalid)?;
            } else {
                missing.get_or_insert(&f.name);
            }
        }
        if let Some(name) = missing {
            return Err(PreparationError::MissingBinding(name.clone()));
        }
        Ok(Self {
            interface,
            options,
            selection,
            reused,
            scalar_fusion: false,
        })
    }
    /// True when this request skipped the runtime reference traversal.
    pub fn reused_selection(&self) -> bool {
        self.reused
    }
    pub fn program(&self) -> &'p Program {
        self.interface.program
    }
    pub fn options(&self) -> &'p Options {
        self.options
    }
    pub fn interface(&self) -> Interface<'p> {
        self.interface
    }
    pub fn called(&self) -> &BTreeSet<usize> {
        &self.selection.called
    }

    /// Walk a selected closure directly, without scanning unrelated functions.
    pub fn emitted_functions(&self) -> impl Iterator<Item = usize> + '_ {
        let all = if self.selection.selected.is_none() {
            self.interface.program.functions.len()
        } else {
            0
        };
        (0..all)
            .chain(self.selection.selected.iter().flatten().copied())
            .filter(|&i| {
                self.interface.program.functions[i].body.is_some()
                    || self.selection.called.contains(&i)
            })
    }

    pub fn emits(&self, id: usize) -> bool {
        self.selection
            .selected
            .as_ref()
            .is_none_or(|ids| ids.contains(&id))
            && (self.interface.program.functions[id].body.is_some()
                || self.selection.called.contains(&id))
    }

    /// Like emitted_functions, walk only the selected closure for a focused run.
    fn emitted_statics(&self) -> impl Iterator<Item = usize> + '_ {
        let all = if self.selection.statics.is_none() {
            self.interface.program.statics.len()
        } else {
            0
        };
        (0..all).chain(self.selection.statics.iter().flatten().copied())
    }

    pub fn emits_static(&self, id: usize) -> bool {
        self.selection
            .statics
            .as_ref()
            .is_none_or(|ids| ids.contains(&id))
    }
}

#[derive(PartialEq, Eq)]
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
