//! Closed native work items. Numbering is local to an item, in first-use
//! order. A call or function address imports a name and signature only.
//! Static operands import an image symbol, including witness tables.
use super::{Binding, Prepared, VerifiedProgram, native_layout, validate_binding};
use proverb_erase::*;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::io::{BufWriter, Write as _};
use std::sync::{Arc, Mutex, OnceLock};

/// One function in arenas of its own, with the signatures, types and data
/// that it refers to.
#[derive(Debug, PartialEq)]
pub struct Unit {
    program: Program,
    binding: Option<Binding>,
}

/// What a function is called wherever its unit is.
pub fn unit_symbol(p: &Program, id: usize) -> String {
    blake3::Hash::from(p.function_symbol(id))
        .to_hex()
        .to_string()
}

/// Independent of either the global or localized static number.
pub fn image_symbol(p: &Program, id: usize) -> String {
    format!("static_{}", blake3::Hash::from(p.data_symbol(id)).to_hex())
}

impl Unit {
    /// Check the localized body with declaration-only image imports.
    pub fn verify(&self, threads: usize) -> Result<(), String> {
        super::verify::verify_unit(self, threads)
    }

    /// Local definition first, then imports in first-use order.
    pub fn symbols(&self) -> Vec<String> {
        (0..self.program.functions.len())
            .map(|id| unit_symbol(&self.program, id))
            .collect()
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// What its function is if that has no body.
    pub fn binding(&self) -> Option<&Binding> {
        self.binding.as_ref()
    }
}

/// A verified recipe pinned to a revision. The local header contains
/// signatures and layouts. The statements stay in the immutable arena.
/// Only slots mentioning a global number need a relocation.
pub struct UnitPlan {
    source: Arc<Program>,
    root: usize,
    recipe: Arc<Recipe>,
}

// No reference to the source arena. A verified link patch can hand the
// header and digest to the next revision without pinning old statements.
struct Recipe {
    header: Program,
    binding: Option<Binding>,
    relocations: Vec<(usize, usize)>,
    digest: OnceLock<[u8; 32]>,
}

// A function index is meaningful only inside one immutable verified
// arena. Allocate a slot only on demand. Plans retain the arena, never
// the table itself, so dropping the last request and revision releases it.
type Slot = Arc<OnceLock<Option<UnitPlan>>>;

#[derive(Default)]
pub(super) struct Plans {
    pub(super) index: super::SelectionIndex,
    current: Mutex<HashMap<usize, Slot>>,
    // Selected bodies may never be demanded. Their qualification contains
    // neither a plan nor references into the previous arena.
    qualified: Mutex<Qualified>,
    prior: HashMap<usize, Arc<Recipe>>,
    directory: Mutex<Option<Directory>>,
}

#[derive(Clone, Default)]
struct Qualified {
    bodies: HashMap<usize, Qualification>,
    /// By function, whether some qualified body has ever referred to it.
    referred: Vec<bool>,
}

impl Qualified {
    fn insert(&mut self, root: usize, body: Qualification, p: &Program) {
        self.referred.resize(p.functions.len(), false);
        super::references(&p.functions[root], |reference| {
            if let super::Reference::Function(id) = reference {
                self.referred[id] = true;
            }
        });
        self.bodies.insert(root, body);
    }
}

struct Resolution {
    slot: Slot,
    reused: bool,
}

impl Plans {
    /// Called only for a verified patch, before other publication overrides.
    /// Every number keeps its meaning, and a function that refers to another
    /// declaration than before is in the patch. Initializers never enter
    /// plans.
    pub(super) fn after_patch(
        mut self: Arc<Self>,
        patch: &chapter13::LinkedPatch,
        ir: &Program,
    ) -> Self {
        // A pinned reader may publish a directory concurrently. Snapshot it
        // before copying qualifications, which only grow in this revision.
        let index = self.index.after_patch(patch, ir);
        let mut directory = self
            .directory
            .lock()
            .expect("unit directory")
            .clone()
            .filter(|d| {
                index
                    .last
                    .lock()
                    .expect("selection")
                    .as_ref()
                    .is_some_and(|s| Arc::ptr_eq(s, &d.selection))
            });
        // Move the historical index in the usual single-owner case.
        // Only visit slots demanded in the last image. Pinned readers keep
        // their own index and their own arena. Skip in-flight work.
        let (mut prior, mut qualified) = match Arc::get_mut(&mut self) {
            Some(owner) => (
                std::mem::take(&mut owner.prior),
                std::mem::take(owner.qualified.get_mut().expect("qualifications")),
            ),
            None => (
                self.prior.clone(),
                self.qualified.lock().expect("qualifications").clone(),
            ),
        };
        for (&id, slot) in self.current.lock().expect("plan table").iter() {
            if let Some(Some(plan)) = slot.get() {
                prior.insert(id, plan.recipe.clone());
            }
        }
        for id in &patch.functions {
            if let Some(d) = &mut directory {
                d.invalidate(*id, &qualified.bodies);
            }
            prior.remove(id);
            qualified.bodies.remove(id);
        }
        Self {
            index,
            directory: Mutex::new(directory),
            prior,
            qualified: Mutex::new(qualified),
            ..Default::default()
        }
    }

    /// The same program publishes these functions differently. A unit has the
    /// linkage of its own function, and none refers to a published one.
    pub(super) fn republish(&mut self, functions: impl Iterator<Item = usize>) {
        let qualified = self.qualified.get_mut().expect("qualifications");
        for id in functions {
            if qualified.referred.get(id).is_some_and(|&referred| referred) {
                *self = Self::default();
                return;
            }
            self.prior.remove(&id);
            qualified.bodies.remove(&id);
        }
        self.index.exports = OnceLock::new();
        *self.directory.get_mut().expect("unit directory") = None;
    }

    fn resolve(&self, request: &UnitRequest) -> Resolution {
        // Only register the slot under the lock. Unrelated requests can
        // localize in parallel and a concurrent duplicate shares one result.
        let slot = self
            .current
            .lock()
            .expect("plan table")
            .entry(request.root)
            .or_default()
            .clone();
        let mut reused = true;
        slot.get_or_init(|| {
            if let Some(recipe) = self.prior.get(&request.root) {
                return Some(UnitPlan {
                    root: request.root,
                    source: request.source.clone(),
                    recipe: recipe.clone(),
                });
            }
            reused = false;
            let (root, binding) = (request.root, request.binding.clone());
            UnitPlan::localize(&request.source, root, binding, request.qualification)
        });
        Resolution { slot, reused }
    }
}

/// A small handle to one eligible function. Eligibility is decided for
/// the complete selected closure before creating an image. Only a request
/// for this function creates its local signature table and relocations.
pub struct UnitRequest {
    source: Arc<Program>,
    root: usize,
    binding: Option<Binding>,
    qualification: Qualification,
    reused_qualification: bool,
    plans: Arc<Plans>,
    local: OnceLock<Resolution>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Qualification {
    // Integer literals and function addresses can require types absent
    // from all locals and signatures, e.g. an immediate indirect call.
    has_implicit_types: bool,
    uses_slots: bool,
}

/// One qualified definition, pinned to its source and the layouts used
/// by the selected closure. No encoded byte buffer is needed to hold it.
pub struct ImageData {
    source: Arc<Program>,
    id: usize,
    data: Arc<DataPlan>,
}

// This is the complete data projection of one verified selection. Only
// unchanged reachable initializers, type layouts and gate symbols can
// carry this allocation into another revision.
struct DataPlan {
    layouts: native_layout::SelectedLayouts,
    entries: Vec<(String, usize)>,
}

/// In-process identity of one initializer and its relocation inputs.
/// A backend can keep it without pinning any program or layouts.
pub struct ImageDataKey {
    data: std::sync::Weak<DataPlan>,
    id: usize,
}

/// Initializer contents for comparing independently linked selections.
/// Compare layout and function identities independently of relocation order.
#[derive(PartialEq, Eq)]
pub struct ImageDefinition {
    layout: native_layout::Layout,
    words: Vec<ImageWord>,
    variants: Vec<usize>,
}

#[derive(PartialEq, Eq)]
enum ImageWord {
    Function([u8; 32]),
    Data([u8; 32]),
    Size(u32),
    Align(u32),
    Offset(u32),
    Spare(u64),
    Enum(u64),
    Literal(Operand),
}

/// Layouts that some units of a program needed, for the next ones.
#[derive(Default)]
pub struct Layouts(native_layout::SelectedLayouts);

impl ImageData {
    /// Initialized data that units can read, if it needs nothing but units.
    pub fn of(verified: &VerifiedProgram, id: usize) -> Option<Self> {
        let p = &verified.program;
        let mut layouts = native_layout::SelectedLayouts::new();
        eligible_data(id, p, &mut layouts)?;
        let entries = vec![];
        Some(Self {
            source: p.clone(),
            id,
            data: Arc::new(DataPlan { layouts, entries }),
        })
    }

    /// Qualification established layouts for both the item and its operands.
    pub fn definition(&self) -> ImageDefinition {
        let layout = |ty| self.layout(ty).expect("qualified initializer layout");
        ImageDefinition {
            layout: layout(self.item().ty).clone(),
            words: self
                .item()
                .init
                .iter()
                .map(|word| match word {
                    Operand::Function(id) => {
                        ImageWord::Function(self.program().function_symbol(*id))
                    }
                    Operand::Address(id) => ImageWord::Data(self.program().data_symbol(*id)),
                    Operand::SizeOf(t) => ImageWord::Size(layout(*t).size),
                    Operand::OffsetOf(t, i) => ImageWord::Offset(layout(*t).fields[*i]),
                    Operand::AlignOf(t) => ImageWord::Align(layout(*t).align),
                    Operand::SpareOf(t, part) => ImageWord::Spare(layout(*t).spare(*part)),
                    Operand::EnumOf(t, i) => {
                        let order = self.program().target.unwrap_or_default().endian;
                        ImageWord::Enum(layout(*t).enum_word(*i, order))
                    }
                    other => ImageWord::Literal(other.clone()),
                })
                .collect(),
            variants: self.item().variants.clone(),
        }
    }

    pub fn key(&self) -> ImageDataKey {
        ImageDataKey {
            data: Arc::downgrade(&self.data),
            id: self.id,
        }
    }

    pub fn matches(&self, key: &ImageDataKey) -> bool {
        self.id == key.id && std::ptr::eq(key.data.as_ptr(), Arc::as_ptr(&self.data))
    }

    pub fn program(&self) -> &Program {
        &self.source
    }
    pub fn item(&self) -> &Static {
        &self.source.statics[self.id]
    }
    pub fn layout(&self, ty: TypeId) -> Option<&native_layout::Layout> {
        self.data.layouts.get(&ty)
    }
}

fn selected_data(
    verified: &VerifiedProgram,
    input: &Prepared<'_>,
) -> Option<native_layout::SelectedLayouts> {
    let p = input.program();
    if !std::ptr::eq(p, verified.program.as_ref()) {
        return None;
    }
    let mut layouts = native_layout::SelectedLayouts::new();
    // Check each selected initializer once, including tables reached
    // only through an address or shared argument. Prepared follows
    // function addresses recursively, even through other tables.
    for id in input.emitted_statics() {
        eligible_data(id, p, &mut layouts)?;
    }
    Some(layouts)
}

impl DataPlan {
    fn new(input: &Prepared<'_>, layouts: native_layout::SelectedLayouts) -> Option<Arc<Self>> {
        let p = input.program();
        let mut entries = Vec::new();
        for id in input.emitted_statics() {
            if layouts.get(&p.statics[id].ty)?.size != 0 {
                entries.push((image_symbol(p, id), id));
            }
        }
        Some(Arc::new(Self { entries, layouts }))
    }

    fn provision(
        self: &Arc<Self>,
        verified: &VerifiedProgram,
        mut provision: impl FnMut(String, ImageData) -> Option<()>,
    ) -> Option<()> {
        for (name, id) in &self.entries {
            provision(
                name.clone(),
                ImageData {
                    source: verified.program.clone(),
                    id: *id,
                    data: self.clone(),
                },
            )?;
        }
        Some(())
    }
}

/// What a selected function without a body is. An image has no functions but
/// those of its program and its runtime.
fn runtime_binding(input: &Prepared<'_>, root: usize) -> Option<Binding> {
    let f = &input.program().functions[root];
    let binding = f.body.is_none().then(|| &input.options().bindings[&f.name]);
    binding.cloned()
}

fn qualify(
    verified: &VerifiedProgram,
    root: usize,
    binding: Option<&Binding>,
    layouts: &mut native_layout::SelectedLayouts,
) -> Option<(Qualification, bool)> {
    if let Some(Binding::External(_)) = binding {
        return None;
    }
    let p = &verified.program;
    let table = &verified.plans.qualified;
    let old = table
        .lock()
        .expect("qualifications")
        .bodies
        .get(&root)
        .copied();
    let reused_qualification = old.is_some();
    let qualification = match old {
        Some(q) => q,
        None => {
            // Qualify outside the table lock. All referenced functions
            // still have to be selected and all data checked above.
            let q = eligible_function(root, p, binding, layouts)?;
            table.lock().expect("qualifications").insert(root, q, p);
            q
        }
    };
    Some((qualification, reused_qualification))
}

// Never pin the old program. The selection survives only a verified patch
// preserving names, generated identities, linkage and reachable edges.
#[derive(Clone)]
struct Directory {
    selection: Arc<super::Selection>,
    symbols: Arc<Symbols>,
    data: Arc<DataPlan>,
    slot_users: usize,
    pending: BTreeSet<usize>,
}

impl Directory {
    // Several patches can land before the next image is requested.
    // Remove the old contribution only on the first invalidation.
    fn invalidate(&mut self, id: usize, qualified: &HashMap<usize, Qualification>) {
        if self
            .selection
            .selected
            .as_ref()
            .is_some_and(|set| set.contains(&id))
            && self.pending.insert(id)
        {
            self.slot_users -= usize::from(qualified[&id].uses_slots);
        }
    }

    fn refresh(mut self, mut slots: impl FnMut(usize) -> Option<usize>) -> Option<Self> {
        for root in std::mem::take(&mut self.pending) {
            self.slot_users += slots(root)?;
        }
        Some(self)
    }
}

#[derive(Default)]
struct Symbols {
    functions: HashMap<String, usize>,
    external: Vec<usize>,
}

/// All selected bodies have passed eligibility. Bind a handle to this
/// revision only when the execution engine requests its symbol.
pub struct UnitCatalog {
    verified: VerifiedProgram,
    directory: Directory,
    fresh: HashSet<usize>,
    reused: bool,
    /// Of the selected functions without a body.
    bindings: HashMap<usize, Binding>,
}

impl UnitCatalog {
    pub fn select(
        verified: &VerifiedProgram,
        input: &Prepared<'_>,
        provision: impl FnMut(String, ImageData) -> Option<()>,
    ) -> Option<Self> {
        if !std::ptr::eq(input.program(), verified.program.as_ref()) {
            return None;
        }
        let table = &verified.plans.directory;
        let cached = table
            .lock()
            .expect("unit directory")
            .clone()
            .filter(|d| Arc::ptr_eq(&d.selection, &input.selection));
        let reused = cached.is_some();
        // Recheck edited bodies in scratch space. A retained data plan
        // already owns every layout needed by the initializer writer.
        let mut layouts = native_layout::SelectedLayouts::new();
        let mut fresh = HashSet::new();
        let mut slots = |root| {
            let binding = runtime_binding(input, root);
            let (q, hit) = qualify(verified, root, binding.as_ref(), &mut layouts)?;
            if !hit {
                fresh.insert(root);
            }
            Some(usize::from(q.uses_slots))
        };
        let directory = if let Some(d) = cached {
            d.refresh(slots)?
        } else {
            let p = input.program();
            // Keep only initializer layouts in the persistent directory.
            let data = DataPlan::new(input, selected_data(verified, input)?)?;
            let mut symbols = Symbols::default();
            let mut slot_users = 0;
            for root in input.emitted_functions() {
                slot_users += slots(root)?;
                if !unit_callable(&p.functions[root]) {
                    symbols.external.push(root);
                }
                if symbols
                    .functions
                    .insert(unit_symbol(p, root), root)
                    .is_some()
                {
                    return None;
                }
            }
            Directory {
                selection: input.selection.clone(),
                symbols: Arc::new(symbols),
                data,
                slot_users,
                pending: BTreeSet::new(),
            }
        };
        directory.data.provision(verified, provision)?;
        *table.lock().expect("unit directory") = Some(directory.clone());
        let declared = input.selection.declarations.iter();
        let bindings = declared.filter_map(|&id| Some((id, runtime_binding(input, id)?)));
        Some(Self {
            bindings: bindings.collect(),
            verified: verified.clone(),
            directory,
            fresh,
            reused,
        })
    }

    /// Exact identity, including data, linkage overrides and selected roots.
    /// The catalog pins both allocations so addresses cannot be recycled.
    pub fn matches_image(&self, input: &Prepared<'_>) -> bool {
        std::ptr::eq(self.verified.program.as_ref(), input.program())
            && Arc::ptr_eq(&self.directory.selection, &input.selection)
    }

    pub fn externals(&self) -> impl Iterator<Item = (&Linkage, String)> {
        let p = &self.verified.program;
        self.directory
            .symbols
            .external
            .iter()
            .map(move |&i| (&p.functions[i].linkage, unit_symbol(p, i)))
    }

    pub fn contains(&self, name: &str) -> bool {
        self.directory.symbols.functions.contains_key(name)
    }

    /// Only a verified patch can transfer this recipe, and it removes
    /// every replaced function. Never qualify or localize a cold symbol.
    pub fn retained_digest(&self, name: &str) -> Option<[u8; 32]> {
        let root = self.directory.symbols.functions.get(name)?;
        self.verified.plans.prior.get(root)?.digest.get().copied()
    }

    pub fn request(&self, name: &str) -> Option<UnitRequest> {
        let root = *self.directory.symbols.functions.get(name)?;
        let qualification = self
            .verified
            .plans
            .qualified
            .lock()
            .expect("qualifications")
            .bodies[&root];
        Some(UnitRequest::new(
            &self.verified,
            root,
            self.bindings.get(&root).cloned(),
            qualification,
            !self.fresh.contains(&root),
        ))
    }

    pub fn uses_slot_stack(&self) -> bool {
        self.directory.slot_users != 0
    }
    pub fn reused_directory(&self) -> bool {
        self.reused
    }
    pub fn qualification_counts(&self) -> (usize, usize) {
        (
            self.directory.symbols.functions.len() - self.fresh.len(),
            self.fresh.len(),
        )
    }
}

impl UnitRequest {
    pub fn selected(verified: &VerifiedProgram, input: &Prepared<'_>) -> Option<Vec<Self>> {
        Self::selected_with_data(verified, input, |_, _| Some(()))
    }

    /// Offer each selected static once with the exact subset of layouts
    /// computed during eligibility, after checking all bodies.
    pub fn selected_with_data(
        verified: &VerifiedProgram,
        input: &Prepared<'_>,
        provision: impl FnMut(String, ImageData) -> Option<()>,
    ) -> Option<Vec<Self>> {
        let mut layouts = selected_data(verified, input)?;
        let mut requests = Vec::new();
        for root in input.emitted_functions() {
            let binding = runtime_binding(input, root);
            let (qualification, reused) = qualify(verified, root, binding.as_ref(), &mut layouts)?;
            requests.push(Self::new(verified, root, binding, qualification, reused));
        }
        DataPlan::new(input, layouts)?.provision(verified, provision)?;
        Some(requests)
    }

    fn new(
        verified: &VerifiedProgram,
        root: usize,
        binding: Option<Binding>,
        qualification: Qualification,
        reused_qualification: bool,
    ) -> Self {
        Self {
            binding,
            source: verified.program.clone(),
            plans: verified.plans.clone(),
            root,
            qualification,
            reused_qualification,
            local: OnceLock::new(),
        }
    }
    /// Collected during qualification so an image can provision storage
    /// without materializing plans for unexecuted functions.
    pub fn uses_slot_stack(&self) -> bool {
        self.qualification.uses_slots
    }

    /// This selection skipped the instruction walk for an unchanged body.
    pub fn reused_qualification(&self) -> bool {
        self.reused_qualification
    }

    pub fn function(&self) -> &Function {
        &self.source.functions[self.root]
    }

    /// An unchanged body may inherit its digest from a verified patch or
    /// another request in this arena, which need no statements. Release the
    /// table lock before hashing or waiting for a localization.
    pub fn fingerprint(&self) -> Option<[u8; 32]> {
        if let Some(recipe) = self.plans.prior.get(&self.root)
            && let Some(&digest) = recipe.digest.get()
        {
            return Some(digest);
        }
        if self.reused_qualification && self.local.get().is_none() {
            let slot = self
                .plans
                .current
                .lock()
                .expect("plan table")
                .get(&self.root)
                .cloned();
            if let Some(Some(plan)) = slot.as_ref().and_then(|slot| slot.get())
                && let Some(&digest) = plan.recipe.digest.get()
            {
                return Some(digest);
            }
        }
        Some(self.plan()?.fingerprint())
    }

    pub fn plan(&self) -> Option<&UnitPlan> {
        self.local
            .get_or_init(|| self.plans.resolve(self))
            .slot
            .get()?
            .as_ref()
    }

    pub fn symbol(&self) -> String {
        unit_symbol(&self.source, self.root)
    }

    pub fn is_materialized(&self) -> bool {
        self.local
            .get()
            .is_some_and(|r| r.slot.get().is_some_and(Option::is_some))
    }

    /// True only if this request actually used a previously built plan.
    pub fn reused_plan(&self) -> bool {
        self.local.get().is_some_and(|r| r.reused) && self.is_materialized()
    }
}

fn scalar(t: &Type) -> bool {
    matches!(
        t,
        Type::Unit
            | Type::Bool
            | Type::U32
            | Type::Char
            | Type::Float(32 | 64)
            | Type::Integer {
                bits: 8 | 16 | 32 | 64 | 128,
                ..
            }
    )
}

fn eligible_type(
    t: TypeId,
    p: &Program,
    layouts: &mut native_layout::SelectedLayouts,
) -> Option<()> {
    if layouts.contains_key(&t) {
        return Some(());
    }
    match p.types[t.0] {
        ref ty if scalar(ty) => {}
        Type::Array(element, _) => eligible_type(element, p, layouts)?,
        Type::Pointer(target) | Type::Slice(target) => {
            // A record may refer to itself through a pointer or slice.
            // Both have fixed layouts independent of the referent.
            native_layout::layout_for(t, p, layouts).ok()?;
            return eligible_type(target, p, layouts);
        }
        Type::FnPtr(ref args, result) => {
            // A signature may mention the record containing this pointer.
            // Its address has a fixed layout independent of the signature.
            // Mark it before walking the cycle. Any unsupported child
            // disqualifies the entire closure and discards this cache.
            native_layout::layout_for(t, p, layouts).ok()?;
            for (_, ty) in args {
                eligible_type(*ty, p, layouts)?;
            }
            return eligible_type(result, p, layouts);
        }
        Type::Struct(i) => {
            for field in &p.structs[i].fields {
                eligible_type(field.ty, p, layouts)?;
            }
        }
        Type::Enum(i) => {
            for field in p.enums[i].variants.iter().flat_map(|v| &v.fields) {
                eligible_type(*field, p, layouts)?;
            }
        }
        _ => return None,
    }
    native_layout::layout_for(t, p, layouts).ok()
}

fn eligible_function(
    root: usize,
    p: &Program,
    binding: Option<&Binding>,
    layouts: &mut native_layout::SelectedLayouts,
) -> Option<Qualification> {
    let source = &p.functions[root];
    for ty in std::iter::once(source.result).chain(source.locals.iter().map(|l| l.ty)) {
        eligible_type(ty, p, layouts)?;
    }
    if source.body.is_none() {
        validate_binding(p, source, binding?).ok()?;
        return Some(Qualification {
            has_implicit_types: false,
            uses_slots: false,
        });
    }
    eligible_body(root, p, layouts)
}

fn eligible_data(
    id: usize,
    p: &Program,
    layouts: &mut native_layout::SelectedLayouts,
) -> Option<()> {
    let data = &p.statics[id];
    // An image holds constants only: a program that writes a static is
    // compiled as a whole.
    if p.writes_static(data) {
        return None;
    }
    eligible_type(data.ty, p, layouts)?;
    for word in &data.init {
        match word {
            Operand::SizeOf(t)
            | Operand::AlignOf(t)
            | Operand::SpareOf(t, _)
            | Operand::EnumOf(t, _) => eligible_type(*t, p, layouts)?,
            Operand::Function(f) if p.functions[*f].linkage.is_internal() => {}
            // A static without storage has no address in an image.
            Operand::Address(id) => {
                let ty = p.statics[*id].ty;
                eligible_type(ty, p, layouts)?;
                (layouts.get(&ty)?.size != 0).then_some(())?;
            }
            o if literal(o) => {}
            _ => return None,
        }
    }
    Some(())
}

/// Whether units can call it among themselves: an internal function, or an
/// imported one, whose unit passes the call on to C.
fn unit_callable(f: &Function) -> bool {
    f.linkage.is_internal() || (f.body.is_none() && f.linkage == Linkage::C)
}

fn eligible_body(
    root: usize,
    p: &Program,
    layouts: &mut native_layout::SelectedLayouts,
) -> Option<Qualification> {
    let mut uses_slots = false;
    let mut has_implicit_types = false;
    // All eligibility decisions precede launch, even for untaken calls.
    // Materializing a callback signature or a literal type can wait.
    let mut operand = |o: &Operand| {
        match o {
            Operand::SizeOf(t)
            | Operand::AlignOf(t)
            | Operand::OffsetOf(t, _)
            | Operand::SpareOf(t, _)
            | Operand::EnumOf(t, _) => eligible_type(*t, p, layouts)?,
            Operand::Function(id) => p.functions[*id].linkage.is_internal().then_some(())?,
            // C calls it by a symbol of the whole program
            Operand::ForeignFn(_) => return None,
            Operand::Read(_) => {}
            _ => literal(o).then_some(())?,
        }
        has_implicit_types |= implicit(o).is_some();
        Some(())
    };
    let source = &p.functions[root];
    for stmt in &source.statements {
        match stmt {
            Stmt::Assign(destination, value) => {
                local(destination)?;
                match value {
                    Value::Call(_, args) | Value::CallPtr(_, args) => {
                        if let Value::CallPtr(o, _) = value {
                            operand(o)?;
                        } else if let Value::Call(id, _) = value
                            && *id != root
                            && !unit_callable(&p.functions[*id])
                        {
                            return None;
                        }
                        for a in args {
                            match a {
                                Arg::Value(o) => operand(o)?,
                                Arg::Moved(p) => operand(&Operand::Read(p.clone()))?,
                                Arg::Shared(_) => {}
                                Arg::Mutable(place) => local(place)?,
                            }
                        }
                    }
                    Value::Use(o)
                    | Value::Not(o)
                    | Value::ArrayRepeat(o)
                    | Value::Count(_, o)
                    | Value::CharConversion(o)
                    | Value::FloatBitConversion(o)
                    | Value::PointerAddress(o)
                    | Value::IsNull(o)
                    | Value::JoinThread(o) => operand(o)?,
                    Value::Neg(_, o) | Value::PointerCast(o, _) | Value::AddressPointer(o) => {
                        operand(o)?
                    }
                    // A flag has a Boolean result. Its conversion target
                    // need not appear in any signature or local.
                    Value::Convert(_, o, to) if scalar(&p.types[to.0]) => operand(o)?,
                    Value::Address(_)
                    | Value::SliceData(_)
                    | Value::Load(_)
                    | Value::Range(..)
                    | Value::Len(..) => {}
                    Value::EmptyPtr | Value::NullPtr => {}
                    Value::SlotMark => uses_slots = true,
                    Value::Slot(size, align) => {
                        uses_slots = true;
                        operand(size)?;
                        operand(align)?;
                    }
                    Value::Prim(_, _, a, b)
                    | Value::PointerTag(a, b)
                    | Value::PointerClear(a, b)
                    | Value::Offset(a, b)
                    | Value::TryAlloc(a, b)
                    | Value::StartThread(a, b) => {
                        operand(a)?;
                        operand(b)?;
                    }
                    Value::Struct(_, args) | Value::Enum(_, _, args) | Value::Array(args) => {
                        for o in args {
                            operand(o)?;
                        }
                    }
                    _ => return None,
                }
            }
            Stmt::SlotRelease(o) => {
                uses_slots = true;
                operand(o)?;
            }
            Stmt::CopyBytes(dst, src, n)
            | Stmt::MoveBytes(dst, src, n)
            | Stmt::SetBytes(dst, src, n) => {
                operand(dst)?;
                operand(src)?;
                operand(n)?;
            }
            // the block's function is in no image yet
            Stmt::Asm(_) => return None,
            Stmt::Atomic { old, at, value, .. } => {
                old.iter().try_for_each(local)?;
                local(at)?;
                value.iter().try_for_each(&mut operand)?;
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
                    local(p)?;
                }
                operand(expected)?;
                operand(new)?;
            }
            Stmt::If(o, ..)
            | Stmt::Case(o, _)
            | Stmt::Return(o)
            | Stmt::Assert(o)
            | Stmt::Free(o)
            | Stmt::Wake { at: o, .. }
            | Stmt::Store(_, o) => operand(o)?,
            Stmt::Wait(at, old) => {
                operand(at)?;
                operand(old)?;
            }
            Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => local(p)?,
            Stmt::Block(_)
            | Stmt::Loop(..)
            | Stmt::Break(_)
            | Stmt::Continue(_)
            | Stmt::Start(_)
            | Stmt::End(_)
            | Stmt::Abort
            | Stmt::Fence(_)
            | Stmt::Unreachable => {}
        }
    }
    Some(Qualification {
        has_implicit_types,
        uses_slots,
    })
}

// Only these operands can need a type absent from the unit's builtins,
// locals and signatures. Keep qualification and localization in sync.
enum Implicit {
    Word,
    Callback(usize),
    Integer(u32, bool),
}

fn implicit(o: &Operand) -> Option<Implicit> {
    match *o {
        Operand::SizeOf(_) | Operand::AlignOf(_) | Operand::OffsetOf(_, _) => Some(Implicit::Word),
        Operand::Function(id) => Some(Implicit::Callback(id)),
        Operand::Integer { bits, signed, .. } if bits != 32 || signed => {
            Some(Implicit::Integer(bits, signed))
        }
        Operand::Read(_)
        | Operand::ForeignFn(_)
        | Operand::Integer { .. }
        | Operand::Address(_)
        | Operand::U32(_)
        | Operand::Char(_)
        | Operand::Bool(_)
        | Operand::SpareOf(..)
        | Operand::EnumOf(..)
        | Operand::Unit => None,
    }
}

impl UnitPlan {
    /// The unit of one function, which needs a binding if it has no body, if
    /// units like it need nothing but each other. Unlike a [`UnitRequest`]
    /// this looks at no other function, and nothing keeps it for the next
    /// program.
    pub fn of(
        verified: &VerifiedProgram,
        function: usize,
        binding: Option<&Binding>,
        layouts: &mut Layouts,
    ) -> Option<Self> {
        let p = &verified.program;
        unit_callable(&p.functions[function]).then_some(())?;
        let binding = binding.filter(|_| p.functions[function].body.is_none());
        let qualification = eligible_function(function, p, binding, &mut layouts.0)?;
        Self::localize(p, function, binding.cloned(), qualification)
    }

    /// The functions and the data of the program that it refers to.
    pub fn references(&self, visit: impl FnMut(super::Reference)) {
        super::references(&self.source.functions[self.root], visit);
    }

    fn localize(
        p: &Arc<Program>,
        root: usize,
        binding: Option<Binding>,
        qualification: Qualification,
    ) -> Option<Self> {
        let source = &p.functions[root];
        let mut f = Function {
            name: source.name.clone(),
            linkage: source.linkage.clone(),
            params: source.params.clone(),
            result: source.result,
            locals: source.locals.clone(),
            body: source.body,
            statements: vec![],
        };
        let mut cx = Localize {
            source: p,
            output: Program {
                target: p.target,
                types: vec![Type::Unit, Type::Bool, Type::U32, Type::Char],
                ..Default::default()
            },
            types: HashMap::new(),
            functions: HashMap::from([(root, 0)]),
            statics: HashMap::new(),
        };
        cx.relocate_symbol(root, 0);
        if qualification.has_implicit_types {
            // Preserve first occurrence order before signature relocation.
            let mut types = Vec::new();
            for stmt in &source.statements {
                stmt.for_each_operand(|o| {
                    let ty = match implicit(o) {
                        Some(Implicit::Callback(id)) => p.functions[id].pointer_type(),
                        Some(Implicit::Word) => p.usize_type(),
                        Some(Implicit::Integer(bits, signed)) => Type::Integer { bits, signed },
                        None => return,
                    };
                    if !types.contains(&ty) {
                        types.push(ty);
                    }
                });
            }
            for ty in &types {
                cx.intern_literal(ty)?;
            }
        }
        cx.signature(&mut f)?;
        let mut relocations = Vec::new();
        for (offset, stmt) in source.statements.iter().enumerate() {
            // A call or constructor can read several data items. Keep
            // one local index per reference in walk order, but omit the
            // entire instruction if every reference is already local.
            let start = relocations.len();
            let mut changed = false;
            stmt.try_for_each_global(|reference| {
                let (old, new) = match reference {
                    GlobalRef::Function(&id) | GlobalRef::ForeignFn(&id) => {
                        (id, cx.import(id).ok_or(())?)
                    }
                    GlobalRef::Static(&id) => (id, cx.data(id).ok_or(())?),
                    GlobalRef::Struct(&id) | GlobalRef::Enum(&id) => {
                        let Stmt::Assign(dest, _) = stmt else {
                            return Err(());
                        };
                        let ty = cx.output.place_ty(&f, dest);
                        let index = match cx.output.types[ty.0] {
                            Type::Struct(i) | Type::Enum(i) => i,
                            _ => return Err(()),
                        };
                        (id, index)
                    }
                    GlobalRef::Type(&id) => (id.0, cx.ty(id).ok_or(())?.0),
                };
                changed |= old != new;
                relocations.push((offset, new));
                Ok(())
            })
            .ok()?;
            if !changed {
                relocations.truncate(start);
            }
        }
        cx.output.functions.insert(0, f);
        Some(Self {
            source: p.clone(),
            root,
            recipe: Arc::new(Recipe {
                header: cx.output,
                binding,
                relocations,
                digest: OnceLock::new(),
            }),
        })
    }

    fn statements(&self) -> impl ExactSizeIterator<Item = Cow<'_, Stmt>> {
        let mut edits = self.recipe.relocations.iter().peekable();
        self.source.functions[self.root]
            .statements
            .iter()
            .enumerate()
            .map(move |(i, s)| {
                if edits.peek().is_some_and(|(at, _)| *at == i) {
                    let mut statement = s.clone();
                    let Ok(()) = statement.try_for_each_global_mut(|reference| {
                        let &(at, new) = edits.next().expect("one index per global reference");
                        debug_assert_eq!(at, i);
                        match reference {
                            GlobalRef::Function(id)
                            | GlobalRef::ForeignFn(id)
                            | GlobalRef::Static(id)
                            | GlobalRef::Struct(id)
                            | GlobalRef::Enum(id) => *id = new,
                            GlobalRef::Type(id) => *id = TypeId(new),
                        }
                        Ok::<_, std::convert::Infallible>(())
                    });
                    Cow::Owned(statement)
                } else {
                    Cow::Borrowed(s)
                }
            })
    }

    /// Compiler-version-scoped key. This walks borrowed instructions on
    /// first demand, without copying them or visiting any callee body.
    pub fn fingerprint(&self) -> [u8; 32] {
        *self
            .recipe
            .digest
            .get_or_init(|| fingerprint(&self.recipe, self.statements()))
    }

    /// The instance in arenas of its own, as the native backend needs it.
    pub fn unit(&self) -> Unit {
        let mut program = self.recipe.header.clone();
        program.functions[0].statements = self.statements().map(Cow::into_owned).collect();
        Unit {
            program,
            binding: self.recipe.binding.clone(),
        }
    }
}

fn fingerprint(
    recipe: &Recipe,
    statements: impl ExactSizeIterator<Item = impl std::borrow::Borrow<Stmt>>,
) -> [u8; 32] {
    // Rust's Hash encoding is build-local. The enclosing cache also
    // includes the exact compiler binary, target and schema version.
    // Most fields are a few bytes, which BLAKE3 takes a block at a time.
    struct Digest(BufWriter<blake3::Hasher>);
    impl Hasher for Digest {
        fn write(&mut self, b: &[u8]) {
            self.0.write_all(b).expect("hashing does not fail");
        }
        fn finish(&self) -> u64 {
            unreachable!("only the whole digest is used")
        }
    }
    let hasher = blake3::Hasher::new_derive_key("proverb native unit v2");
    let mut h = Digest(BufWriter::with_capacity(4096, hasher));
    recipe.header.hash(&mut h);
    recipe.binding.hash(&mut h);
    statements.len().hash(&mut h);
    for stmt in statements {
        stmt.borrow().hash(&mut h);
    }
    let hasher = h.0.into_inner().expect("hashing does not fail");
    hasher.finalize().into()
}

fn local(p: &Place) -> Option<()> {
    matches!(p.root, Root::Local(_)).then_some(())
}
fn literal(o: &Operand) -> bool {
    matches!(
        o,
        Operand::Unit
            | Operand::Bool(_)
            | Operand::U32(_)
            | Operand::Char(_)
            | Operand::Integer {
                bits: 8 | 16 | 32 | 64 | 128,
                ..
            }
    )
}

struct Localize<'a> {
    source: &'a Program,
    output: Program,
    types: HashMap<TypeId, TypeId>,
    functions: HashMap<usize, usize>,
    statics: HashMap<usize, usize>,
}
impl Localize<'_> {
    fn signature(&mut self, f: &mut Function) -> Option<()> {
        f.result = self.ty(f.result)?;
        for l in &mut f.locals {
            l.ty = self.ty(l.ty)?;
        }
        Some(())
    }

    fn data(&mut self, id: usize) -> Option<usize> {
        if let Some(&index) = self.statics.get(&id) {
            return Some(index);
        }
        // The revision owns the definition. Keep its layout and identity
        // but never import functions or types used solely to build its bytes.
        let source = &self.source.statics[id];
        let data = Static {
            name: source.name.clone(),
            ty: self.ty(source.ty)?,
            init: vec![],
            variants: vec![],
        };
        let index = self.output.statics.len();
        if let Some(&key) = self.source.generated_data.get(&id) {
            self.output.generated_data.insert(index, key);
        }
        self.output.statics.push(data);
        self.statics.insert(id, index);
        Some(index)
    }

    fn relocate_symbol(&mut self, source: usize, local: usize) {
        if let Some(&key) = self.source.generated_symbols.get(&source) {
            self.output.generated_symbols.insert(local, key);
        }
    }

    fn import(&mut self, id: usize) -> Option<usize> {
        if let Some(&index) = self.functions.get(&id) {
            return Some(index);
        }
        let f = &self.source.functions[id];
        if !unit_callable(f) {
            return None;
        }
        let mut sig = Function {
            name: f.name.clone(),
            linkage: f.linkage.clone(),
            params: f.params.clone(),
            result: f.result,
            locals: vec![],
            body: None,
            statements: vec![],
        };
        for param in &mut sig.params {
            let ty = f.locals[param.local.0].ty;
            param.local = LocalId(sig.locals.len());
            sig.locals.push(Local {
                name: String::new(),
                ty,
            });
        }
        self.signature(&mut sig)?;
        self.output.functions.push(sig);
        let index = self.output.functions.len(); // zero reserved for root
        self.relocate_symbol(id, index);
        self.functions.insert(id, index);
        Some(index)
    }

    /// Intern implicit and named types together, after translating the
    /// signature into this unit's numbering. Children precede pointers.
    fn intern_literal(&mut self, t: &Type) -> Option<usize> {
        let mut t = t.clone();
        match &mut t {
            Type::Pointer(ty) | Type::Array(ty, _) | Type::Slice(ty) => *ty = self.ty(*ty)?,
            Type::FnPtr(params, result) => {
                for (_, ty) in params {
                    *ty = self.ty(*ty)?;
                }
                *result = self.ty(*result)?;
            }
            _ => {}
        }
        let types = &mut self.output.types;
        Some(types.iter().position(|item| *item == t).unwrap_or_else(|| {
            types.push(t);
            types.len() - 1
        }))
    }

    fn ty(&mut self, id: TypeId) -> Option<TypeId> {
        if let Some(&new) = self.types.get(&id) {
            return Some(new);
        }
        let original = &self.source.types[id.0];
        let i = match original {
            Type::Unit => 0,
            Type::Bool => 1,
            Type::U32 => 2,
            Type::Char => 3,
            Type::Integer { .. }
            | Type::Float(_)
            | Type::Pointer(_)
            | Type::FnPtr(..)
            | Type::ForeignFn
            | Type::Array(..)
            | Type::Slice(_) => self.intern_literal(original)?,
            Type::Struct(_) | Type::Enum(_) => self.output.types.len(),
        };
        self.types.insert(id, TypeId(i));
        match original {
            Type::Struct(k) => {
                let at = self.output.structs.len();
                self.output.types.push(Type::Struct(at));
                self.output.structs.push(self.source.structs[*k].clone());
                for (i, field) in self.source.structs[*k].fields.iter().enumerate() {
                    self.output.structs[at].fields[i].ty = self.ty(field.ty)?;
                }
            }
            Type::Enum(k) => {
                let at = self.output.enums.len();
                self.output.types.push(Type::Enum(at));
                self.output.enums.push(self.source.enums[*k].clone());
                if let Some(tag) = self.source.enums[*k].tag {
                    self.output.enums[at].tag = Some(self.ty(tag)?);
                }
                for (i, variant) in self.source.enums[*k].variants.iter().enumerate() {
                    for (j, &ty) in variant.fields.iter().enumerate() {
                        self.output.enums[at].variants[i].fields[j] = self.ty(ty)?;
                    }
                }
            }
            _ => {}
        }
        Some(TypeId(i))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Options, verify::same_import};

    fn plans(shift: bool, literal: u32) -> (UnitRequest, UnitRequest) {
        let leaf = Function {
            name: "leaf".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![],
            body: Some(StmtId(0)),
            statements: vec![Stmt::Return(Operand::U32(literal))],
        };
        let at = usize::from(shift);
        let root = Function {
            name: "caller".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![Local {
                name: "result".into(),
                ty: TypeId(0),
            }],
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(Place::local(LocalId(0)), Value::Call(at, vec![])),
                Stmt::Return(Operand::Read(Place::local(LocalId(0)))),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
        };
        let mut functions = vec![leaf, root];
        if shift {
            functions.insert(
                0,
                Function {
                    name: "unrelated".into(),
                    ..functions[0].clone()
                },
            );
        }
        let program = VerifiedProgram::new(
            Program {
                types: vec![Type::U32, Type::Bool, Type::Unit],
                functions: functions.into(),
                ..Default::default()
            },
            1,
        )
        .unwrap();
        let options = Options::default();
        let prepared = Prepared::for_roots(program.interface(), &options, &[at + 1]).unwrap();
        let mut selected = UnitRequest::selected(&program, &prepared).unwrap();
        assert_eq!(selected.len(), 2);
        (selected.pop().unwrap(), selected.pop().unwrap())
    }

    #[test]
    fn directory_requires_unique_selected_symbols_and_the_exact_revision() {
        let (caller, leaf) = plans(false, 42);
        let mut p = (*caller.source).clone();
        p.generated_symbols
            .insert(caller.root, p.function_symbol(leaf.root));
        let other = VerifiedProgram::new(p.clone(), 1).unwrap();
        let verified = VerifiedProgram::new(p, 1).unwrap();
        let opts = Options::default();
        let prepare = |root| Prepared::for_roots(verified.interface(), &opts, &[root]).unwrap();
        let single = prepare(leaf.root);
        assert!(UnitCatalog::select(&other, &single, |_, _| Some(())).is_none());
        let pinned = UnitCatalog::select(&verified, &single, |_, _| Some(())).unwrap();
        assert!(!pinned.reused_directory());
        let warm = UnitCatalog::select(&verified, &prepare(leaf.root), |_, _| Some(())).unwrap();
        assert!(warm.reused_directory());
        assert_eq!(warm.qualification_counts(), (1, 0));
        assert!(UnitCatalog::select(&verified, &prepare(caller.root), |_, _| Some(())).is_none());
        assert!(verified.plans.current.lock().unwrap().is_empty());
        assert_eq!(pinned.request(&leaf.symbol()).unwrap().root, leaf.root);
    }

    #[test]
    fn generated_imports_keep_their_identity_across_local_numbering() {
        let pair = |shift, key| {
            let (request, _) = plans(shift, 42);
            let mut p = (*request.source).clone();
            let root = request.root;
            let leaf = root - 1;
            p.functions[leaf].name = p.functions[root].name.clone();
            p.generated_symbols.insert(root, [1; 32]);
            p.generated_symbols.insert(leaf, [key; 32]);
            let p = VerifiedProgram::new(p, 1).unwrap();
            let options = Options::default();
            let input = Prepared::for_roots(p.interface(), &options, &[root]).unwrap();
            let mut selected = UnitRequest::selected(&p, &input).unwrap();
            let caller = selected.pop().unwrap();
            let leaf = selected.pop().unwrap();
            assert_ne!(caller.symbol(), leaf.symbol());
            let plan = caller.plan().unwrap();
            let unit = plan.unit();
            assert_eq!(unit.symbols(), [caller.symbol(), leaf.symbol()]);
            let callee = leaf.plan().unwrap();
            assert_eq!(callee.unit().symbols(), [leaf.symbol()]);
            (unit, plan.fingerprint())
        };
        let original = pair(false, 2);
        assert_eq!(original, pair(true, 2));
        let changed = pair(true, 3);
        assert_ne!(original.0, changed.0);
        assert_ne!(original.1, changed.1);
    }

    #[test]
    fn carried_recipes_never_pin_an_old_arena_or_materialize_unrequested_functions() {
        let (old, callee) = plans(false, 42);
        let arena = Arc::downgrade(&old.source);
        let digest = old.fingerprint().unwrap();
        let unit = old.plan().unwrap().unit();
        assert!(!callee.is_materialized());
        let patch = chapter13::LinkedPatch::default();
        let next = old.plans.clone().after_patch(&patch, &old.source);
        drop((old, callee));
        assert!(arena.upgrade().is_none());
        let (mut request, _) = plans(false, 42);
        // Another revision can pass without the caller ever being requested.
        request.plans = Arc::new(Arc::new(next).after_patch(&patch, &request.source));
        assert_eq!(request.plans.prior.len(), 1);
        assert_eq!(request.fingerprint(), Some(digest));
        assert!(request.plans.current.lock().unwrap().is_empty());
        assert!(!request.is_materialized());
        let plan = request.plan().unwrap();
        assert!(request.reused_plan());
        assert!(Arc::ptr_eq(&plan.source, &request.source));
        assert_eq!(plan.unit(), unit);
    }

    #[test]
    fn digest_lookup_after_a_patch_binds_only_the_edited_body() {
        let (old_caller, old_leaf) = plans(false, 42);
        let caller_key = old_caller.fingerprint().unwrap();
        let leaf_key = old_leaf.fingerprint().unwrap();
        let mut patch = chapter13::LinkedPatch::default();
        patch.functions.push(old_leaf.root);
        let (mut caller, mut leaf) = plans(false, 43);
        let next = Arc::new(old_caller.plans.clone().after_patch(&patch, &caller.source));
        caller.plans = next.clone();
        leaf.plans = next.clone();

        assert_eq!(caller.fingerprint(), Some(caller_key));
        assert!(!caller.is_materialized());
        assert_ne!(leaf.fingerprint().unwrap(), leaf_key);
        assert!(leaf.is_materialized());
        assert_eq!(next.current.lock().unwrap().len(), 1);

        // Compiling the caller again takes its body from the current arena.
        let plan = caller.plan().unwrap();
        assert_eq!(plan.unit(), old_caller.plan().unwrap().unit());
        plan.unit().verify(1).unwrap();
        assert!(Arc::ptr_eq(&plan.source, &caller.source));
        assert_eq!(old_leaf.fingerprint(), Some(leaf_key));
    }

    #[test]
    fn qualification_moves_only_for_unchanged_bodies_and_does_not_create_plans() {
        let (caller, leaf) = plans(false, 42);
        let mut patch = chapter13::LinkedPatch::default();
        patch.functions.push(leaf.root);
        let next = caller.plans.clone().after_patch(&patch, &caller.source);
        let saved = &next.qualified.lock().unwrap().bodies;
        assert_eq!(saved.len(), 1);
        assert_eq!(saved[&caller.root], caller.qualification);
        assert!(next.prior.is_empty());
        assert!(next.current.lock().unwrap().is_empty());
        assert_eq!(caller.plans.qualified.lock().unwrap().bodies.len(), 2);
    }

    #[test]
    fn publishing_a_function_drops_its_plan_and_those_that_refer_to_it() {
        for (published, kept) in [(0, vec![1]), (1, vec![])] {
            let (caller, leaf) = plans(false, 42);
            let ids = [caller.root, leaf.root];
            assert!(caller.fingerprint() != leaf.fingerprint());
            let patch = chapter13::LinkedPatch::default();
            let mut next = caller.plans.clone().after_patch(&patch, &caller.source);
            assert_eq!(next.prior.len(), 2);
            next.republish([ids[published]].into_iter());
            let kept: Vec<_> = kept.into_iter().map(|i: usize| ids[i]).collect();
            assert_eq!(next.prior.keys().copied().collect::<Vec<_>>(), kept);
            let qualified = next.qualified.lock().unwrap();
            assert_eq!(qualified.bodies.keys().copied().collect::<Vec<_>>(), kept);
        }
    }

    #[test]
    fn only_an_unchanged_import_can_keep_caller_recipes() {
        let (_, leaf) = plans(false, 42);
        let mut old = leaf.function().clone();
        old.locals.push(Local {
            name: "x".into(),
            ty: TypeId(0),
        });
        old.params.push(Param {
            local: LocalId(0),
            mode: Mode::Value,
            limits: None,
            apart: true,
        });
        let mut new = old.clone();
        new.locals[0].name = "y".into();
        new.statements[0] = Stmt::Return(Operand::U32(17));
        assert!(same_import(&old, &new));
        new.locals[0].ty = TypeId(1);
        assert!(!same_import(&old, &new));
        for edit in [
            |f: &mut Function| f.name.push('x'),
            |f: &mut Function| f.linkage = Linkage::Export("export".into()),
            |f: &mut Function| f.result = TypeId(1),
            |f: &mut Function| f.params[0].mode = Mode::Shared,
            |f: &mut Function| f.body = None,
        ] {
            let mut changed = old.clone();
            edit(&mut changed);
            assert!(!same_import(&old, &changed));
        }
    }

    #[test]
    fn concurrent_selections_share_only_demanded_plans_within_one_revision() {
        let (request, _) = plans(false, 42);
        let program = VerifiedProgram::new((*request.source).clone(), 1).unwrap();
        let options = Options::default();
        let select = |verified: &VerifiedProgram| {
            let input =
                Prepared::for_roots(verified.interface(), &options, &[request.root]).unwrap();
            let mut requests = UnitRequest::selected(verified, &input).unwrap();
            assert!(!requests[0].is_materialized());
            requests.pop().unwrap()
        };
        let left = select(&program);
        let right = select(&program.clone());
        assert!(!left.reused_qualification());
        assert!(right.reused_qualification());
        assert_eq!(left.qualification, right.qualification);
        assert!(program.plans.current.lock().unwrap().is_empty());
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let worker = scope.spawn(|| {
                barrier.wait();
                left.plan().unwrap()
            });
            barrier.wait();
            let b = right.plan().unwrap();
            assert!(std::ptr::eq(worker.join().unwrap(), b));
        });
        assert_ne!(left.reused_plan(), right.reused_plan());
        assert_eq!(program.plans.current.lock().unwrap().len(), 1);
        let warm = select(&program);
        let digest = left.plan().unwrap().fingerprint();
        assert_eq!(warm.fingerprint(), Some(digest));
        assert!(!warm.is_materialized());
        assert!(std::ptr::eq(left.plan().unwrap(), warm.plan().unwrap()));
        assert!(warm.reused_plan());
        let fresh = VerifiedProgram::new((*request.source).clone(), 1).unwrap();
        let other = select(&fresh);
        assert!(!std::ptr::eq(left.plan().unwrap(), other.plan().unwrap()));
        assert!(!other.reused_plan());
        let arena = Arc::downgrade(&program.program);
        drop((program, left, right, warm));
        assert!(arena.upgrade().is_none());
    }

    #[test]
    fn fixed_arrays_relocate_the_element_and_key_the_length() {
        let array = |shift: bool, count| {
            let mut types = vec![Type::Unit, Type::U32, Type::Bool];
            if shift {
                types.push(Type::Char);
            }
            let elt = TypeId(types.len());
            types.push(Type::Integer {
                signed: false,
                bits: 16,
            });
            let arr = TypeId(types.len());
            types.push(Type::Array(elt, count));
            let dst = Place::local(LocalId(0));
            let function = Function {
                name: "repeat".into(),
                linkage: Linkage::Internal,
                params: vec![],
                result: arr,
                locals: vec![Local {
                    name: "xs".into(),
                    ty: arr,
                }],
                body: Some(StmtId(2)),
                statements: vec![
                    Stmt::Assign(
                        dst.clone(),
                        Value::ArrayRepeat(Operand::Integer {
                            signed: false,
                            bits: 16,
                            value: IntegerValue::Unsigned(42),
                        }),
                    ),
                    Stmt::Return(Operand::Read(dst)),
                    Stmt::Block(vec![StmtId(0), StmtId(1)]),
                ],
            };
            let verified = VerifiedProgram::new(
                Program {
                    types,
                    functions: vec![function].into(),
                    ..Default::default()
                },
                1,
            )
            .unwrap();
            let options = Options::default();
            let prepared = Prepared::for_roots(verified.interface(), &options, &[0]).unwrap();
            let requests = UnitRequest::selected(&verified, &prepared).unwrap();
            let local = requests[0].plan().unwrap().unit();
            let p = local.program();
            let Type::Array(item, n) = p.types[p.functions[0].result.0] else {
                panic!()
            };
            assert_eq!(n, count);
            assert_eq!(
                p.types[item.0],
                Type::Integer {
                    signed: false,
                    bits: 16
                }
            );
            local
        };
        assert_eq!(array(false, 8), array(true, 8));
        assert_ne!(array(false, 8), array(false, 9));
    }

    #[test]
    fn shared_storage_relocates_layout_operands_and_marks_the_image() {
        let word = Program::default().usize_type();
        let ty = TypeId(2);
        let ptr = TypeId(4);
        let place = |i| Place::local(LocalId(i));
        let read = |i| Operand::Read(place(i));
        let statements = vec![
            Stmt::Assign(place(0), Value::SlotMark),
            Stmt::Assign(
                place(1),
                Value::Slot(Operand::SizeOf(ty), Operand::AlignOf(ty)),
            ),
            Stmt::Assign(
                place(2),
                Value::Slot(Operand::SizeOf(ty), Operand::AlignOf(ty)),
            ),
            Stmt::SetBytes(
                read(1),
                Operand::Integer {
                    bits: 8,
                    signed: false,
                    value: IntegerValue::Unsigned(0),
                },
                Operand::SizeOf(ty),
            ),
            Stmt::Store(LocalId(1), Operand::U32(73)),
            Stmt::CopyBytes(read(2), read(1), Operand::SizeOf(ty)),
            Stmt::MoveBytes(read(1), read(2), Operand::SizeOf(ty)),
            Stmt::Assign(place(3), Value::Load(LocalId(2))),
            Stmt::SlotRelease(read(0)),
            Stmt::Return(read(3)),
            Stmt::Block((0..10).map(StmtId).collect()),
        ];
        let f = Function {
            name: "slots".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: ty,
            locals: [TypeId(3), ptr, ptr, ty]
                .into_iter()
                .enumerate()
                .map(|(i, ty)| Local {
                    name: format!("v{i}"),
                    ty,
                })
                .collect(),
            body: Some(StmtId(10)),
            statements,
        };
        let program = VerifiedProgram::new(
            Program {
                types: vec![
                    Type::Bool,
                    Type::Unit,
                    Type::U32,
                    word,
                    Type::Pointer(ty),
                    Type::Integer {
                        bits: 8,
                        signed: false,
                    },
                ],
                functions: vec![f].into(),
                ..Default::default()
            },
            1,
        )
        .unwrap();
        let opts = Options::default();
        let input = Prepared::for_roots(program.interface(), &opts, &[0]).unwrap();
        let requests = UnitRequest::selected(&program, &input).unwrap();
        let catalog = UnitCatalog::select(&program, &input, |_, _| Some(())).unwrap();
        assert!(catalog.uses_slot_stack());
        // A second edit before launch has no saved qualification left
        // to remove. A failed refresh may not consume the pending check.
        let mut pending = catalog.directory.clone();
        pending.invalidate(0, &program.plans.qualified.lock().unwrap().bodies);
        pending.invalidate(0, &HashMap::new());
        assert_eq!(pending.slot_users, 0);
        assert!(pending.clone().refresh(|_| None).is_none());
        let without = pending.clone().refresh(|_| Some(0)).unwrap();
        assert_eq!(without.slot_users, 0);
        let restored = pending.refresh(|_| Some(1)).unwrap();
        assert_eq!(restored.slot_users, 1);
        assert!(restored.pending.is_empty());
        assert!(catalog.uses_slot_stack());
        assert!(requests[0].uses_slot_stack());
        assert!(!requests[0].is_materialized());
        let plan = requests[0].plan().unwrap();
        let unit = plan.unit();
        assert!(unit.program().uses_slot_stack());
        unit.verify(1).unwrap();
    }

    fn isolated_value(value: Value, result: TypeId, extra: Type) -> Option<Unit> {
        let dst = Place::local(LocalId(0));
        let f = Function {
            name: "probe".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result,
            locals: vec![Local {
                name: "answer".into(),
                ty: result,
            }],
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(dst.clone(), value),
                Stmt::Return(Operand::Read(dst)),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
        };
        let program = VerifiedProgram::new(
            Program {
                types: vec![Type::Bool, Type::Unit, Type::U32, extra],
                functions: vec![f].into(),
                ..Default::default()
            },
            1,
        )
        .unwrap();
        let opts = Options::default();
        let input = Prepared::for_roots(program.interface(), &opts, &[0]).unwrap();
        let requests = UnitRequest::selected(&program, &input)?;
        let plan = requests[0].plan().unwrap();
        let unit = plan.unit();
        unit.verify(1).unwrap();
        Some(unit)
    }

    #[test]
    fn literal_only_comparisons_keep_their_operand_type() {
        for bits in [8, 16, 32, 64, 128] {
            let int = Type::Integer { bits, signed: true };
            let literal = |i| Operand::Integer {
                bits,
                signed: true,
                value: IntegerValue::Signed(i),
            };
            let value = Value::Prim(Op::Lt, Overflow::Checked, literal(-1), literal(0));
            let unit = isolated_value(value, TypeId(0), int.clone());
            assert_eq!(
                unit.unwrap()
                    .program()
                    .types
                    .iter()
                    .filter(|t| **t == int)
                    .count(),
                1
            );
        }
    }

    #[test]
    fn standalone_integer_operations_retain_hidden_types_and_checked_paths() {
        let boolean = TypeId(0);
        let u32_ty = TypeId(2);
        let extra = TypeId(3);
        let i8_ty = Type::Integer {
            bits: 8,
            signed: true,
        };
        let negative = Operand::Integer {
            bits: 8,
            signed: true,
            value: IntegerValue::Signed(-128),
        };
        let one = Operand::U32(1);
        let accepts = |v, result| isolated_value(v, result, i8_ty.clone()).is_some();
        for mode in [
            Overflow::Flag,
            Overflow::Checked,
            Overflow::Wrapping,
            Overflow::Proved,
        ] {
            let result = |ty| if mode == Overflow::Flag { boolean } else { ty };
            assert!(accepts(Value::Neg(mode, negative.clone()), result(extra)));
            assert!(accepts(
                Value::Prim(Op::Add, mode, one.clone(), one.clone()),
                result(u32_ty)
            ));
            assert!(accepts(
                Value::Convert(mode, one.clone(), extra),
                result(extra)
            ));
            assert!(accepts(
                Value::Prim(Op::Shl, mode, one.clone(), one.clone()),
                result(u32_ty)
            ));
            if mode != Overflow::Flag {
                assert!(accepts(
                    Value::Prim(Op::Div, mode, one.clone(), one.clone()),
                    u32_ty
                ));
                assert!(accepts(
                    Value::Prim(Op::Shr, mode, one.clone(), negative.clone()),
                    u32_ty
                ));
            }
        }
        assert!(
            isolated_value(
                Value::Convert(Overflow::Flag, one.clone(), extra),
                boolean,
                Type::Integer {
                    bits: 128,
                    signed: false
                }
            )
            .is_some()
        );
        assert!(accepts(Value::Count(CountOp::Ones, one), u32_ty));
        assert!(
            isolated_value(Value::CharConversion(Operand::Char(65)), u32_ty, Type::Char).is_some()
        );
    }

    fn data_plan(shift: bool, value: u32) -> (UnitRequest, Vec<ImageData>) {
        let data = |name: &str, value| Static {
            name: name.to_string(),
            ty: TypeId(0),
            init: vec![Operand::U32(value)],
            variants: vec![],
        };
        let mut statics = vec![data("left", 20), data("right", value)];
        if shift {
            statics.insert(0, data("other", 99));
        }
        let read = |i: usize| Operand::Read(Place::static_(usize::from(shift) + i));
        let dst = Place::local(LocalId(0));
        let f = Function {
            name: "sum".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![Local {
                name: "tmp".into(),
                ty: TypeId(0),
            }],
            body: Some(StmtId(3)),
            statements: vec![
                Stmt::Assign(
                    dst.clone(),
                    Value::Prim(Op::Add, Overflow::Wrapping, read(1), read(0)),
                ),
                Stmt::Assign(
                    dst.clone(),
                    Value::Prim(
                        Op::Sub,
                        Overflow::Wrapping,
                        Operand::Read(dst.clone()),
                        read(0),
                    ),
                ),
                Stmt::Return(Operand::Read(dst)),
                Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]),
            ],
        };
        let program = VerifiedProgram::new(
            Program {
                types: vec![Type::U32, Type::Bool, Type::Unit],
                functions: vec![f].into(),
                generated_data: [(usize::from(shift) + 1, [19; 32])].into(),
                statics: statics.into(),
                ..Default::default()
            },
            1,
        )
        .unwrap();
        let opts = Options::default();
        let input = Prepared::for_roots(program.interface(), &opts, &[0]).unwrap();
        let mut data = Vec::new();
        let request = UnitRequest::selected_with_data(&program, &input, |_, item| {
            data.push(item);
            Some(())
        })
        .unwrap()
        .pop()
        .unwrap();
        (request, data)
    }

    #[test]
    fn changed_static_is_checked_even_when_all_functions_are_retained() {
        let (request, _) = data_plan(true, 22);
        let mut p = (*request.source).clone();
        let mut patch = chapter13::LinkedPatch::of(&p);
        patch.statics.push(2);
        p.statics[2].init = vec![Operand::Bool(true)];
        let verified = VerifiedProgram::new((*request.source).clone(), 1).unwrap();
        let incremental =
            crate::verify::verify_after(&p, Some((&patch, &verified.types.index)), 1).unwrap_err();
        assert!(incremental.contains("type mismatch"));
        assert_eq!(incremental, crate::verify(&p, 2).unwrap_err());
    }

    #[test]
    fn selection_depends_on_referenced_data_only() {
        let (request, _) = data_plan(true, 22);
        let index = &request.plans.index;
        let mut patch = chapter13::LinkedPatch::default();
        patch.statics.push(0); // unused
        let kept = index.after_patch(&patch, &request.source);
        assert!(kept.last.lock().unwrap().is_some());
        patch.statics.push(2); // a referenced table may change its function addresses
        let dropped = index.after_patch(&patch, &request.source);
        assert!(dropped.last.lock().unwrap().is_none());

        let (unshifted, _) = data_plan(false, 22);
        let body = &request.source.functions[0];
        assert!(!crate::same_references(
            body,
            &unshifted.source.functions[0]
        ));
    }

    #[test]
    fn initializer_keys_require_the_same_selected_data_and_slot() {
        let (request, _) = data_plan(true, 22);
        let mut program = VerifiedProgram::new((*request.source).clone(), 1).unwrap();
        let collect = |verified: &VerifiedProgram| {
            let opts = Options::default();
            let input = Prepared::for_roots(verified.interface(), &opts, &[0]).unwrap();
            let mut items = Vec::new();
            UnitCatalog::select(verified, &input, |_, item| {
                items.push(item);
                Some(())
            })
            .unwrap();
            items
        };
        let old = collect(&program);
        let key = old[1].key();
        assert!(!old[0].matches(&key));
        assert!(collect(&program)[1].matches(&key));
        let mut patch = chapter13::LinkedPatch::default();
        patch.statics.push(0);
        program.plans = Arc::new(program.plans.after_patch(&patch, &program.program));
        assert!(collect(&program)[1].matches(&key));
        patch.statics.push(2);
        Arc::make_mut(&mut program.program).statics[2].init[0] = Operand::U32(23);
        program.plans = Arc::new(program.plans.after_patch(&patch, &program.program));
        let edited = collect(&program);
        assert!(!edited[1].matches(&key));
        assert_eq!(edited[1].item().init, [Operand::U32(23)]);
        assert_eq!(old[1].item().init, [Operand::U32(22)]);
        drop(old);
        assert!(key.data.upgrade().is_none());
    }

    #[test]
    fn image_data_keeps_the_selected_revision_and_layouts() {
        let (_, earlier) = data_plan(false, 22);
        let (_, later) = data_plan(true, 24);
        for (data, value) in [(&earlier, 22), (&later, 24)] {
            assert_eq!(data.len(), 2);
            assert!(Arc::ptr_eq(&data[0].data, &data[1].data));
            let right = data.iter().find(|d| d.item().name == "right").unwrap();
            assert_eq!(right.item().init, [Operand::U32(value)]);
            assert_eq!(right.layout(right.item().ty).unwrap().size, 4);
        }
    }

    #[test]
    fn data_imports_follow_first_read_and_ignore_initializer_edits() {
        let (original, _) = data_plan(false, 22);
        let (shifted, _) = data_plan(true, 22);
        let (changed, _) = data_plan(true, 24);
        assert!(!original.is_materialized());
        let plan = original.plan().unwrap();
        let unit = plan.unit();
        assert_eq!(shifted.plan().unwrap().unit(), unit);
        assert_eq!(plan.fingerprint(), shifted.plan().unwrap().fingerprint());
        let edited = changed.plan().unwrap();
        assert_eq!(plan.fingerprint(), edited.fingerprint());
        assert_eq!(edited.unit(), unit);
        let p = unit.program();
        assert_eq!(p.statics.len(), 2);
        assert_eq!(p.data_symbol(0), [19; 32]);
        assert_ne!(p.data_symbol(1), [19; 32]);
        assert_eq!(p.statics[0].name, "right");
        assert_eq!(p.statics[1].name, "left");
        assert!(p.statics.iter().all(|s| s.init.is_empty()));
        assert!(crate::verify(p, 1).is_err());
        assert_ne!(image_symbol(p, 0), image_symbol(p, 1));
        assert_eq!(p.statics[0].ty, TypeId(2));
        assert_eq!(
            p.functions[0].statements[0].operands(),
            [
                &Operand::Read(Place::static_(0)),
                &Operand::Read(Place::static_(1)),
            ]
        );
        assert_eq!(
            p.functions[0].statements[1].operands()[1],
            &Operand::Read(Place::static_(1))
        );
        unit.verify(1).unwrap();
    }

    #[test]
    fn units_ignore_global_indices_and_callee_bodies() {
        let (caller, leaf) = plans(false, 19);
        let (other, edited) = plans(true, 20);
        assert!(!caller.is_materialized() && !leaf.is_materialized());
        let caller = caller.plan().unwrap();
        let other = other.plan().unwrap();
        assert!(caller.recipe.digest.get().is_none());
        assert_eq!(caller.fingerprint(), other.fingerprint());
        let unit = other.unit();
        assert_eq!(caller.unit(), unit);
        assert_eq!(unit.program().functions.len(), 2);
        assert_eq!(unit.program().functions[1].name, "leaf");
        assert!(unit.program().functions[1].statements.is_empty());
        assert!(matches!(
            unit.program().functions[0].statements[0],
            Stmt::Assign(_, Value::Call(1, _))
        ));
        assert!(!leaf.is_materialized() && !edited.is_materialized());
        let leaf = leaf.plan().unwrap();
        let edited = edited.plan().unwrap();
        assert_ne!(leaf.fingerprint(), edited.fingerprint());
        assert_ne!(leaf.unit(), edited.unit());
        assert_eq!(
            edited.unit().program().functions[0].statements,
            [Stmt::Return(Operand::U32(20))]
        );
    }

    fn indirect(shift: bool, entries: usize) -> UnitRequest {
        let (caller, leaf) = plans(shift, if shift { 20 } else { 19 });
        let mut p = (*caller.source).clone();
        if shift {
            p.types.push(Type::Char);
        }
        let signature = TypeId(p.types.len());
        p.types.push(leaf.function().pointer_type());
        let address = Operand::Function(leaf.root);
        let callee = if entries != 0 {
            let ty = TypeId(p.types.len());
            p.types.push(Type::Struct(0));
            p.structs.push(Struct {
                name: "Table".into(),
                linkage: Linkage::Internal,
                copy: true,
                discard: true,
                has_erased_fields: false,
                foreign: false,
                align: None,
                shared_writes: false,
                numbers: vec![],
                fields: (0..entries)
                    .map(|i| Field {
                        name: format!("get{i}"),
                        ty: signature,
                    })
                    .collect(),
            });
            p.statics.push(Static {
                name: "ops".into(),
                ty,
                init: vec![address; entries],
                variants: vec![],
            });
            Operand::Read(Place::static_(0).field(entries - 1))
        } else {
            address
        };
        p.functions[caller.root].statements[0] =
            Stmt::Assign(Place::local(LocalId(0)), Value::CallPtr(callee, vec![]));
        let program = VerifiedProgram::new(p, 1).unwrap();
        let opts = Options::default();
        let input = Prepared::for_roots(program.interface(), &opts, &[caller.root]).unwrap();
        let mut requests = UnitRequest::selected(&program, &input).unwrap();
        assert_eq!(requests.len(), 2);
        requests.pop().unwrap()
    }

    #[test]
    fn implicit_types_are_local_to_the_first_requested_body() {
        let caller = indirect(false, 0);
        let mut p = (*caller.source).clone();
        let int = Type::Integer {
            bits: 16,
            signed: true,
        };
        p.types.push(int.clone());
        let f = &mut p.functions[caller.root];
        f.locals.push(Local {
            name: "flag".into(),
            ty: TypeId(1),
        });
        let literal = Operand::Integer {
            bits: 16,
            signed: true,
            value: IntegerValue::Signed(-1),
        };
        f.statements.insert(
            1,
            Stmt::Assign(
                Place::local(LocalId(1)),
                Value::Prim(Op::Lt, Overflow::Checked, literal.clone(), literal),
            ),
        );
        f.statements[3] = Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]);
        f.body = Some(StmtId(3));

        let verified = VerifiedProgram::new(p, 1).unwrap();
        let opts = Options::default();
        let input = Prepared::for_roots(verified.interface(), &opts, &[caller.root]).unwrap();
        let catalog = UnitCatalog::select(&verified, &input, |_, _| Some(())).unwrap();
        assert_eq!(catalog.qualification_counts(), (0, 2));
        assert!(verified.plans.current.lock().unwrap().is_empty());
        let request = catalog.request(&caller.symbol()).unwrap();
        assert!(request.qualification.has_implicit_types);
        assert!(!request.is_materialized());
        let plan = request.plan().unwrap();
        let unit = plan.unit();
        unit.verify(1).unwrap();
        // Address before integer in instruction order. No signature or
        // local mentions either implicit type. Repeated literals share it.
        assert_eq!(
            &unit.program().types[4..],
            &[Type::FnPtr(vec![], TypeId(2)), int]
        );
        assert_eq!(verified.plans.current.lock().unwrap().len(), 1);
        let leaf = catalog.request(&unit_symbol(&caller.source, 0)).unwrap();
        assert!(!leaf.qualification.has_implicit_types);
        assert!(!leaf.is_materialized());
    }

    #[test]
    fn indirect_calls_import_only_the_relocated_signature() {
        for entries in [0, 1, 3] {
            let caller = indirect(false, entries);
            let changed = indirect(true, entries);
            let plan = caller.plan().unwrap();
            let unit = plan.unit();
            assert_eq!(changed.plan().unwrap().unit(), unit);
            let p = unit.program();
            unit.verify(1).unwrap();
            if entries != 0 {
                assert_eq!(p.functions.len(), 1);
                assert!(p.statics[0].init.is_empty());
                assert!(matches!(&p.functions[0].statements[0],
                    Stmt::Assign(_, Value::CallPtr(Operand::Read(place), _))
                    if *place == Place::static_(0).field(entries - 1)));
            } else {
                assert_eq!(p.functions[1].name, "leaf");
                assert!(p.functions[1].body.is_none());
                assert_eq!(
                    p.types
                        .iter()
                        .filter(|t| **t == p.functions[1].pointer_type())
                        .count(),
                    1
                );

                assert!(matches!(
                    p.functions[0].statements[0],
                    Stmt::Assign(_, Value::CallPtr(Operand::Function(1), _))
                ));
            }
        }
    }

    fn witness(shift: bool, bits: u32) -> UnitRequest {
        let request = indirect(shift, 3);
        let mut p = (*request.source).clone();
        let table = p.statics[0].ty;
        let word = TypeId(p.types.len());
        p.types.push(p.usize_type());
        let measured = TypeId(p.types.len());
        p.types.push(Type::Integer { bits, signed: true });
        for field in &mut p.structs[0].fields[..2] {
            field.ty = word;
        }
        p.statics[0].init[0] = Operand::SizeOf(measured);
        p.statics[0].init[1] = Operand::AlignOf(measured);
        let ptr = TypeId(p.types.len());
        p.types.push(Type::Pointer(table));
        let f = &mut p.functions[request.root];
        let borrow = Place::local(LocalId(f.locals.len()));
        f.locals.push(Local {
            name: "record".into(),
            ty: ptr,
        });
        f.statements[0] = Stmt::Assign(
            Place::local(LocalId(0)),
            Value::CallPtr(Operand::Read(borrow.clone().deref().field(2)), vec![]),
        );
        f.statements
            .insert(0, Stmt::Assign(borrow, Value::Address(Place::static_(0))));
        f.statements[3] = Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]);
        f.body = Some(StmtId(3));
        let program = VerifiedProgram::new(p, 1).unwrap();
        let options = Options::default();
        let input = Prepared::for_roots(program.interface(), &options, &[request.root]).unwrap();
        UnitRequest::selected(&program, &input)
            .unwrap()
            .pop()
            .unwrap()
    }

    #[test]
    fn witness_reader_imports_only_the_table_layout() {
        let initial = witness(false, 16);
        let shifted = witness(true, 16);
        let changed = witness(false, 64);
        let plan = initial.plan().unwrap();
        assert_eq!(plan.unit(), shifted.plan().unwrap().unit());
        assert_eq!(plan.fingerprint(), changed.plan().unwrap().fingerprint());
        let unit = changed.plan().unwrap().unit();
        let p = unit.program();
        unit.verify(1).unwrap();
        let data = &p.statics[0];
        assert!(data.init.is_empty());
        assert_eq!(p.functions.len(), 1);
        assert_eq!(
            p.types[p.functions[0].locals[1].ty.0],
            Type::Pointer(data.ty)
        );
    }

    #[test]
    fn a_callback_can_take_its_own_record_when_the_whole_cycle_qualifies() {
        for extra in [false, true] {
            let (_, leaf) = plans(false, 42);
            let mut p = (*leaf.source).clone();
            let record = TypeId(p.types.len());
            p.types.push(Type::Struct(0));
            let signature = TypeId(p.types.len());
            p.types
                .push(Type::FnPtr(vec![(Mode::Value, record)], TypeId(0)));
            let mut fields = vec![Field {
                name: "call".into(),
                ty: signature,
            }];
            if extra {
                fields.extend((0..3).map(|i| Field {
                    name: format!("extra{i}"),
                    ty: TypeId(0),
                }));
            }
            p.structs.push(Struct {
                name: "Recursive".into(),
                linkage: Linkage::Internal,
                copy: true,
                discard: true,
                has_erased_fields: false,
                foreign: false,
                align: None,
                shared_writes: false,
                numbers: vec![],
                fields,
            });
            // Start at the pointer so localization must reuse the nominal
            // record and intern just one signature on the back edge.
            p.functions[leaf.root].locals.push(Local {
                name: "f".into(),
                ty: signature,
            });
            let program = VerifiedProgram::new(p, 1).unwrap();
            let opts = Options::default();
            let input = Prepared::for_roots(program.interface(), &opts, &[leaf.root]).unwrap();
            let selected = UnitRequest::selected(&program, &input);
            let selected = selected.unwrap();
            let plan = selected[0].plan().unwrap();
            let unit = plan.unit();
            unit.verify(1).unwrap();
            assert_eq!(
                unit.program().structs[0].fields[0].ty,
                unit.program().functions[0].locals[0].ty
            );
        }
    }
}
