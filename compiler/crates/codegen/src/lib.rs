//! Shared backend preparation. This is an invariant check, not a proof checker.
mod entry;
mod foreign;
pub use foreign::{
    beside as c_beside, identifier as c_identifier, member as c_member, pointer as c_pointer,
};
pub mod frame;
pub mod native_layout;
pub use entry::{CheckedMain, Entry, validate_entry_roots};
mod unit;
mod verify;
use proverb_erase::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock};
pub use unit::{
    ImageData, ImageDataKey, ImageDefinition, Layouts, Unit, UnitCatalog, UnitPlan, UnitRequest,
    image_symbol, unit_symbol,
};
pub use verify::verify;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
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
                // what std itself imports from the C library
                ("std::ffi::strlen", Binding::External("strlen".into())),
            ]
            .into_iter()
            .map(|(n, b)| (n.to_string(), b))
            .collect(),
            threads: 0,
        }
    }

    /// These functions as well are C functions of these names, which the
    /// linker finds (`trust.import`). C has one function for all the
    /// instances in `p` of a generic import.
    pub fn with_imports(mut self, p: &Program, imports: &[(String, String)]) -> Self {
        let external = |symbol: &String| Binding::External(symbol.clone());
        let instances = p.imported_instances.iter().filter_map(|(&id, declared)| {
            let (_, symbol) = imports.iter().find(|(name, _)| name == declared)?;
            Some((p.functions[id].name.clone(), external(symbol)))
        });
        let imports = imports
            .iter()
            .map(|(name, symbol)| (name.clone(), external(symbol)));
        self.bindings.extend(imports.chain(instances));
        self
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

    /// The same closure as a build, including addresses in dictionaries.
    /// A check can inspect it before any bindings have been supplied.
    pub fn reachable_from(
        &self,
        root: usize,
    ) -> std::result::Result<BTreeSet<usize>, PreparationError> {
        let selection = Selection::build(self.program, Some(&[root]))?;
        Ok(selection.selected.expect("selection with an explicit root"))
    }
}

/// Publication can assign external names without changing any code or
/// runtime type. Keeping this operation closed preserves linker evidence.
#[derive(Default, PartialEq, Eq)]
pub struct Exports {
    pub functions: BTreeMap<usize, String>,
    pub structs: BTreeMap<usize, String>,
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

    /// Publish again what a patch wrote with the linkage it has in its
    /// program. A patch only adds types.
    fn restore(&self, program: &mut Program, patch: &chapter13::LinkedPatch) {
        for slot in &patch.functions {
            if let Some(name) = self.functions.get(slot) {
                program.functions[*slot].linkage = Linkage::Export(name.clone());
            }
        }
    }

    /// The functions that only one of the two publishes, or each under a name
    /// of its own. None if they publish other structs.
    fn differences<'a>(&'a self, other: &'a Self) -> Option<impl Iterator<Item = usize>> {
        let of = |a: &'a Self, b: &'a Self| {
            let differs =
                move |(slot, name): &(&usize, &String)| b.functions.get(slot) != Some(name);
            a.functions.iter().filter(differs).map(|(&slot, _)| slot)
        };
        (self.structs == other.structs).then(|| of(self, other).chain(of(other, self)))
    }

    /// Give what these published the linkage that it has in `ir`.
    fn withdraw(&self, program: &mut Program, ir: &Program) {
        for &slot in self.functions.keys() {
            program.functions[slot]
                .linkage
                .clone_from(&ir.functions[slot].linkage);
        }
        for &slot in self.structs.keys() {
            program.structs[slot]
                .linkage
                .clone_from(&ir.structs[slot].linkage);
        }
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
            let (retained, index) = verify::verify_after(ir, patch, threads)?;
            let stable = patch.is_some_and(|(delta, _)| verify::stable_interface(delta, ir, None));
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
        exports: Arc<Exports>,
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
        let (retained_checks, index) = verify::verify_after(ir, patch, threads)?;
        let patch = patch.map(|(delta, _)| delta);
        let (mut reuse, mut plans, mut reused_foreign) = Default::default();
        if let (Some(old), Some(delta)) = (previous, patch) {
            let same = |old: &Arc<Exports>| Arc::ptr_eq(old, &exports) || *old == exports;
            let renamed = !old.exports.as_ref().is_some_and(same);
            reused_foreign = !renamed && verify::stable_interface(delta, ir, Some(&exports));
            let before = old.exports.as_deref();
            if let Some(changed) = before.and_then(|old| old.differences(&exports)) {
                plans = old.plans.after_patch(delta, ir);
                if renamed {
                    plans.republish(changed);
                }
            }
            reuse = Arc::try_unwrap(old.program).ok().map(|mut program| {
                if let Some(old) = old.exports.filter(|_| renamed) {
                    old.withdraw(&mut program, ir);
                }
                delta.apply(&mut program, ir);
                if !renamed {
                    exports.restore(&mut program, delta);
                }
                (program, delta.functions.len(), !renamed)
            });
        }
        let (mut program, copied_functions, published) =
            reuse.unwrap_or_else(|| (ir.as_ref().clone(), ir.functions.len(), false));
        if !published {
            exports.apply(&mut program)?;
        }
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
                exports: Some(exports),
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
        let (retained, index) = verify::verify_after(&program, patch, threads)?;
        let patch = patch.map(|(delta, _)| delta);
        let (plans, reused_foreign) = match (previous, patch) {
            (Some(old), Some(delta)) if old.exports.is_none() => (
                old.plans.clone().after_patch(delta, &program),
                verify::stable_interface(delta, &program, None),
            ),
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

    /// The slots of the exported functions, in order. The programs that
    /// follow this one share them while they export the same functions.
    pub fn exported_slots(&self) -> &Arc<[usize]> {
        self.plans.index.exports.get_or_init(|| {
            self.program
                .functions
                .iter()
                .enumerate()
                .filter_map(|(i, f)| matches!(f.linkage, Linkage::Export(_)).then_some(i))
                .collect()
        })
    }

    pub fn exported_functions(&self) -> impl Iterator<Item = (usize, &str)> {
        let functions = &self.program.functions;
        self.exported_slots().iter().map(|&i| {
            let Linkage::Export(name) = &functions[i].linkage else {
                unreachable!("verified export index")
            };
            (i, name.as_str())
        })
    }

    pub fn program(&self) -> &Arc<Program> {
        &self.program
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
    exports: OnceLock<Arc<[usize]>>,
    last: Mutex<Option<Arc<Selection>>>,
}

impl SelectionIndex {
    // Called only after checking the publication overrides. A patch leaves
    // the numbers of functions and data fixed.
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
                    let new = &ir.functions[i];
                    !selected.contains(&i)
                        || old.is_some_and(|old| {
                            old.body.is_some() == new.body.is_some() && same_references(old, new)
                        })
                })
            });
        let internal = |f: Option<&Function>| f.is_none_or(|f| f.linkage.is_internal());
        let published = patch
            .replaced()
            .any(|(i, old)| internal(old) != internal(Some(&ir.functions[i])));
        Self {
            exports: if published {
                OnceLock::new()
            } else {
                self.exports.clone()
            },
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
                    Reference::Function(id) | Reference::ForeignFn(id) => {
                        called.insert(id);
                        todo.push(id);
                    }
                    Reference::Static(id) => {
                        // A dictionary stores addresses of methods, drop glue
                        // and other dictionaries. The methods' bodies may
                        // themselves reference further tables.
                        let statics = statics.as_mut().unwrap();
                        let mut data = vec![id];
                        while let Some(id) = data.pop() {
                            if !statics.insert(id) {
                                continue;
                            }
                            for operand in &program.statics[id].init {
                                match operand {
                                    Operand::Function(g) => {
                                        called.insert(*g);
                                        todo.push(*g);
                                    }
                                    Operand::Address(id) => data.push(*id),
                                    _ => {}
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
                    if let Reference::Function(id) | Reference::ForeignFn(id) = referenced {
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
                // a call through a pointer needs no binding
                .filter(|&id| program.functions[id].through().is_none())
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
        Self::for_all(interface, options)
    }

    /// Every function and all data of a verified program.
    pub fn for_all(
        interface: Interface<'p>,
        options: &'p Options,
    ) -> std::result::Result<Self, PreparationError> {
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
    /// The symbol by which foreign code calls a function that it can call: its
    /// exported name, the C function of an import, or a name of this program's.
    pub fn foreign_symbol(&self, id: usize) -> String {
        let f = &self.interface.program.functions[id];
        match (&f.linkage, self.options.bindings.get(&f.name)) {
            (Linkage::Export(name), _) => name.clone(),
            (_, Some(Binding::External(symbol))) if f.body.is_none() => symbol.clone(),
            _ => format!("pv_c{id}"),
        }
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
    /// A function by the address that foreign code calls.
    ForeignFn(usize),
    Static(usize),
}

/// All function addresses, direct calls and statics visible to a runtime body.
/// An indirect call can reach any address retained by this walk.
pub fn references(function: &Function, mut visit: impl FnMut(Reference)) {
    for stmt in &function.statements {
        let Ok(()) = stmt.try_for_each_global(|reference| {
            match reference {
                GlobalRef::Function(i) => visit(Reference::Function(*i)),
                GlobalRef::ForeignFn(i) => visit(Reference::ForeignFn(*i)),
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
