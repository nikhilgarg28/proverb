//! Lower runtime instances against a sealed revision. The publisher
//! assigns dense IDs in discovery order and immediately queues new
//! callees and table entries. No worker waits on another instance.
//! This preserves the breadth-first IDs of the serial collector.

use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::{self as c, List, Ty};
use proverb_core::intern::{FxMap, FxSet, Name};
use proverb_work::Pending;
use std::collections::HashSet;
use std::sync::{Arc, Mutex};

use super::body::{LocalSlots, Lowered, TableAt, lower, thunk_abi};
use super::data::{self, Given};
use super::mentions::Mentions;
use super::ty::{ClosedType, RTy, RTyKind};
use super::{
    Cx, Entries, Instance, InstanceKey, Key, Policy, Table, runtime_members, trait_decl,
    unsupported,
};
use crate::Result;
use crate::ir::*;

pub(super) fn lower_one(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let mut item = lower(cx, inst).map_err(|mut e| {
        e.function = Some(inst.name.to_string());
        e
    })?;
    let slots = &mut item.slots;
    slots.receivers = (slots.tables.iter())
        .map(|(_, t, evidence)| cx.closed_type(t, evidence))
        .collect::<Result<_>>()?;
    if !matches!(&*inst.key, InstanceKey::Function { arguments, .. } if arguments.is_empty()) {
        item.slots.generated_symbol = Some(inst.key.symbol());
    }
    Ok(item)
}

pub(crate) fn link(
    cx: &Cx<'_>,
    policy: Policy,
    threads: usize,
    foreign: Option<&super::Foreign>,
) -> Result<Program> {
    link_roots(cx, Roots::All(foreign), policy, threads)
}

/// A program linked once. Nothing extends it later.
pub(super) fn link_roots(
    cx: &Cx<'_>,
    roots: Roots<'_>,
    policy: Policy,
    threads: usize,
) -> Result<Program> {
    link_with(
        cx,
        (roots, policy.entries),
        threads,
        |_| None,
        |inst| lower_one(cx, &inst).map(Lowered::into_parts),
        |slots| slots,
        |_, _| {},
    )
    .map(|(program, _)| program)
}

/// Both counts come from the same validated prefix. A declaration
/// without a body in that prefix cannot be used to inline a client body.
#[derive(Clone, Copy, Default)]
pub(super) struct Prebuilt {
    pub(super) fns: usize,
    pub(super) bodies: usize,
}

pub(super) fn prebuilt(
    st: &proverb_store::terms::Store,
    p: &c::Program,
    library: Option<&c::kernel::LibraryKernel>,
) -> Prebuilt {
    let library = library.and_then(|library| library.prefix(st, p));
    library.map_or_else(Prebuilt::default, |library| Prebuilt {
        fns: library.fns.len(),
        bodies: library.bodies.len(),
    })
}

#[derive(Clone, Copy)]
pub(super) enum Roots<'a> {
    /// Every function that can start a program, but for those of a library
    /// that was translated when it was made.
    All(Option<&'a super::Foreign>),
    Selected(&'a [Instance]),
}

/// A function to lower, and the slot that calls of it already use.
pub(super) type Job = (usize, Instance);

/// A table made for some receiver, with its data slot.
struct Row {
    table: Table,
    slot: usize,
    evidence: c::List<c::Ev>,
    /// The slots of the type arguments that it leads to.
    blocks: Vec<usize>,
}

/// What the numbers of a linked program stand for. A session keeps it with
/// the program, and a later revision extends both: a number keeps its
/// meaning for as long as something can refer to it.
#[derive(Default)]
pub(super) struct Index {
    types: FxMap<RTy, TypeId>,
    typed: Mentions<RTy>,
    nodes: FxMap<Type, TypeId>,
    functions: FxMap<Key, usize>,
    /// The function slots given out so far, vacant ones included.
    slots: usize,
    vacant: Vec<usize>,
    /// The slot of each runtime static by name, once it has one.
    sources: FxMap<String, usize>,
    // Compare complete bounds within a receiver's bucket. Printed names
    // omit logical indices and are not evidence of equal declarations.
    tables: FxMap<ClosedType, Vec<Row>>,
    /// Each table by its receiver and data slot.
    tabled: Mentions<(ClosedType, usize)>,
    families: FxMap<Name, Family>,
    /// What each function stands behind, once an edit has asked for it. An
    /// implementation that is another now can be among that.
    behind: Option<Behind>,
}

/// The members that each function implements.
type Behind = FxMap<Name, FxSet<MemberAt>>;

/// A member of an implementation: the trait, the implementation's name where
/// it has one, and the member's place.
type MemberAt = (Name, Option<Name>, usize);

impl Index {
    pub fn function(&self, key: &Key) -> Option<usize> {
        self.functions.get(key).copied()
    }

    /// How many functions have a slot.
    pub fn held(&self) -> usize {
        self.functions.len()
    }

    fn set(&mut self, t: &RTy, id: TypeId) {
        self.types.insert(*t, id);
        self.typed.add(t, |each| t.names(each));
    }

    /// What stands in a vacant slot: a declaration nothing refers to.
    pub fn empty(&self) -> Function {
        Function {
            name: String::new(),
            linkage: crate::Linkage::Internal,
            params: vec![],
            result: self.nodes[&Type::Unit],
            locals: vec![],
            body: None,
            statements: vec![],
        }
    }

    /// Forget a function that nothing refers to any more. Its slot stays
    /// empty until [`Index::reuse`] hands it on.
    pub fn remove(&mut self, key: &Key) {
        self.functions.remove(key);
        if let InstanceKey::Uncalled { r#trait, member } = &**key
            && let Some(family) = self.families.get_mut(r#trait)
            && let Some(at) = family.members.iter().position(|name| name == member)
        {
            family.uncalled[at] = None;
        }
    }

    /// Forget the types and tables of declarations that say something else
    /// now. Whatever refers to one of these has to be linked again, and asks
    /// for a new one then.
    pub fn forget(&mut self, names: &FxSet<String>) -> Forgotten {
        let types = self.typed.of(names).into_iter();
        let types = types.map(|t| {
            self.typed.remove(&t, |each| t.names(each));
            self.types.remove(&t).expect("the number of a type")
        });
        let types = types.collect();
        // The members that are called come back with their callers.
        for name in names {
            self.families.remove(&Name::new(name));
        }
        let mut slots = vec![];
        for row in self.tabled.of(names) {
            let (receiver, slot) = &row;
            let tables = self.tables.get_mut(receiver).expect("the tables of a type");
            let at = tables.iter().position(|other| other.slot == *slot);
            let Row {
                table,
                evidence,
                blocks,
                ..
            } = tables.swap_remove(at.expect("the table of a slot"));
            if tables.is_empty() {
                self.tables.remove(receiver);
            }
            (self.tabled).remove(&row, |each| table.names(receiver, &evidence, each));
            if let Table::Members(bound) = &table
                && let Some(family) = self.families.get_mut(&bound.r#trait.as_str().into())
            {
                family.tables.retain(|other| other.slot != *slot);
            }
            slots.push(*slot);
            slots.extend(blocks);
        }
        slots.sort_unstable();
        #[cfg(debug_assertions)]
        self.has_none_of(names);
        Forgotten {
            tables: slots,
            types,
        }
    }

    #[cfg(debug_assertions)]
    fn has_none_of(&self, names: &FxSet<String>) {
        use super::mentions::any;
        for t in self.types.keys() {
            assert!(!any(names, |each| t.names(each)), "{t}");
        }
        let mut slots = HashSet::new();
        for (receiver, tables) in &self.tables {
            for row in tables {
                slots.insert(&row.slot);
                let named = any(names, |each| {
                    row.table.names(receiver, &row.evidence, each);
                });
                assert!(!named, "{:?}", row.table);
            }
        }
        for (name, family) in &self.families {
            assert!(!names.contains(&**name), "{name}");
            let mut tables = family.tables.iter();
            assert!(tables.all(|table| slots.contains(&table.slot)), "{name}");
        }
    }

    /// Let later functions have these slots. A caller is linked again only
    /// if its own instructions change, so a slot must not pass from one
    /// function to another within one revision.
    pub fn reuse(&mut self, slots: impl IntoIterator<Item = usize>) {
        self.vacant.extend(slots);
    }

    /// The slot of the function `key`, and whether it is a new one.
    fn slot(&mut self, key: &Key) -> (usize, bool) {
        if let Some(slot) = self.function(key) {
            return (slot, false);
        }
        let slot = self.vacant.pop().unwrap_or_else(|| {
            self.slots += 1;
            self.slots - 1
        });
        self.functions.insert(*key, slot);
        (slot, true)
    }
}

/// Numbers that nothing may refer to any more.
#[derive(Default)]
pub(super) struct Forgotten {
    pub tables: Vec<usize>,
    pub types: HashSet<TypeId>,
}

/// Note which functions the entries of a table lead to. They are the same
/// ones for every table of an implementation.
fn note(cx: &Cx<'_>, behind: &mut Behind, family: &Family, table: &TableOf) {
    let of = table.members.family();
    for (at, member) in family.members.iter().enumerate() {
        if let Some(function) = table.members.runs(cx, member) {
            let members = behind.entry(function).or_default();
            members.insert((of, table.implementation, at));
        }
    }
}

/// The member tables of one trait. A table's entry for a member is lowered
/// once some reachable body calls that member through a table, in whichever
/// order the two are met.
struct Family {
    members: Vec<Name>,
    called: Vec<bool>,
    /// The function that stands for each member that is not called, once a
    /// table has it.
    uncalled: Vec<Option<usize>>,
    tables: Vec<TableOf>,
}

/// A member table of a trait.
#[derive(Clone)]
struct TableOf {
    /// its data slot
    slot: usize,
    /// what its entries are
    members: Arc<data::Members>,
    implementation: Option<Name>,
}

impl Family {
    fn new(cx: &Cx<'_>, name: &str, entries: Entries) -> Result<Self> {
        let members: Vec<_> = runtime_members(cx, name)?
            .into_iter()
            .map(|(member, _)| member.as_str().into())
            .collect();
        Ok(Self {
            called: vec![entries == Entries::All; members.len()],
            uncalled: vec![None; members.len()],
            members,
            tables: vec![],
        })
    }
}

/// A table before it has a slot.
struct Drawing {
    symbol: [u8; 32],
    recipe: data::Recipe,
    /// The blocks that its entries will read, where that is known already.
    blocks: [Option<Block>; 2],
    /// Whether shared bodies fit the table, where that is known already.
    fits: [Option<bool>; 2],
}

/// A block of type arguments before it has a slot.
struct Block {
    symbol: [u8; 32],
    name: String,
    words: Vec<(TableAt, ClosedType)>,
}

impl Block {
    fn new(cx: &Cx<'_>, members: &data::Members, given: Given) -> Result<Self> {
        let words = data::block(cx, members, given)?;
        let words = words.into_iter().map(|at| {
            let receiver = cx.closed_type(&at.1, &at.2)?;
            Ok((at, receiver))
        });
        Ok(Self {
            symbol: members.arguments(cx.st, given)?.symbol(),
            name: members.block_name(given),
            words: words.collect::<Result<_>>()?,
        })
    }
}

impl Drawing {
    fn new(cx: &Cx<'_>, (table, t, evidence): &TableAt, receiver: &ClosedType) -> Result<Self> {
        let key = match table {
            Table::Record => super::DataKey::Record(receiver.clone()),
            Table::Enum => super::DataKey::Enum(receiver.clone()),
            Table::Members(b) => super::DataKey::members(cx.st, receiver.clone(), b)?,
        };
        Ok(Self {
            symbol: key.symbol(),
            recipe: data::table(cx, table, t, evidence, receiver)?,
            blocks: [None, None],
            fits: [None, None],
        })
    }
}

/// The tables that the bodies of a program refer to, each made once by the
/// first worker that lowers such a body. The collector is a single thread,
/// and all it has to do then is to give them slots.
#[derive(Default)]
pub(super) struct Drawings(Mutex<FxMap<ClosedType, Vec<(Table, Slot)>>>);

/// Locked until the table is made.
type Slot = Arc<Mutex<Option<Result<Drawing>>>>;

impl Drawings {
    /// Only where the collector has other threads to help it.
    pub fn for_workers(threads: usize) -> Option<Self> {
        (proverb_work::workers(threads) > 1).then(Self::default)
    }

    pub fn make(&self, cx: &Cx<'_>, l: &LocalSlots) {
        for (at, receiver) in l.tables.iter().zip(&l.receivers) {
            self.make_one(cx, at, receiver);
        }
    }

    /// Make a table with all that it can lead to.
    fn make_one(&self, cx: &Cx<'_>, at: &TableAt, receiver: &ClosedType) {
        let (table, ..) = at;
        let slot = Slot::default();
        let mut value = slot.lock().unwrap();
        {
            let mut made = self.0.lock().unwrap();
            let made = made.entry(receiver.clone()).or_default();
            if made.iter().any(|(other, _)| other == table) {
                return;
            }
            made.push((table.clone(), slot.clone()));
        }
        let mut drawing = Drawing::new(cx, at, receiver);
        let mut words = vec![];
        if let Ok(drawing) = &mut drawing
            && let Some((members, _)) = &drawing.recipe.members
        {
            for given in Given::ALL.into_iter().filter(|g| members.asks(cx, *g)) {
                drawing.fits[given as usize] = Some(members.fits(cx, given));
            }
            for given in Given::ALL.into_iter().filter(|g| members.expects(cx, *g)) {
                // The linker reports a failure if it needs the block.
                let Ok(block) = Block::new(cx, members, given) else {
                    continue;
                };
                words.extend(block.words.iter().cloned());
                drawing.blocks[given as usize] = Some(block);
            }
        }
        *value = Some(drawing);
        // The table is there for whoever waits for it before the next one.
        drop(value);
        for (at, receiver) in &words {
            self.make_one(cx, at, receiver);
        }
    }

    fn take(&self, table: &Table, receiver: &ClosedType) -> Option<Result<Drawing>> {
        let slot = {
            let made = self.0.lock().unwrap();
            let (_, slot) = made
                .get(receiver)?
                .iter()
                .find(|(other, _)| other == table)?;
            slot.clone()
        };
        slot.lock().unwrap().take()
    }
}

/// The collector determines discovery, relocation and diagnostic order.
/// One-shot producers move their function and slots here. Live producers
/// replay hits in place and lend the slots from the retained entry.
pub(super) fn link_with<M: Send>(
    cx: &Cx<'_>,
    (roots, entries): (Roots<'_>, Entries),
    threads: usize,
    mut replay: impl FnMut(&Instance) -> Option<Result<(Function, M)>>,
    produce: impl Fn(Instance) -> Result<(Function, M)> + Sync,
    slots_of: impl Fn(&M) -> &LocalSlots + Sync,
    mut retain: impl FnMut(usize, M),
) -> Result<(Program, Index)> {
    let mut index = Index::default();
    let mut program = Arc::new(Program {
        target: Some(cx.target),
        ..Program::default()
    });
    let drawings = Drawings::for_workers(threads);
    let mut linker = Linker::new(cx, entries, &mut index, &mut program);
    linker.drawings = drawings.as_ref();
    linker.scalars();
    let mut jobs = vec![];
    if let Roots::Selected(selected) = roots {
        for root in selected {
            jobs.extend(linker.job(root));
        }
    } else {
        // Skip before indexing. Iterating through a mapped prefix decodes every signature.
        for i in cx.prebuilt.fns..cx.p.fns.len() {
            let (name, sig) = &cx.p.fns[i];
            let Some(root) = Instance::root(name, sig) else {
                continue;
            };
            let Some(job) = linker.job(&root) else {
                return Err(unsupported("two functions of one name"));
            };
            jobs.push(job);
            jobs.extend(linker.result_job(cx, name, sig)?);
        }
        // Batch linking reserves all source statics in declaration order.
        for i in 0..cx.statics.len() {
            linker.source(i);
            linker.callbacks(i, |job| jobs.push(job))?;
        }
    }
    // Preserve diagnostic precedence. Discovery failures precede any
    // relocation failure, even as we overlap the two.
    let mut link_error = None;
    proverb_work::discover_with_replay(
        jobs.into_iter(),
        threads,
        |(_, inst)| replay(inst),
        |(_, inst)| {
            let (function, metadata) = produce(inst)?;
            if let Some(drawings) = &drawings {
                drawings.make(cx, slots_of(&metadata));
            }
            Ok((function, metadata))
        },
        |slot, result, pending| {
            let (function, metadata) = result?;
            let imports = linker.discover(slots_of(&metadata), pending)?;
            if link_error.is_none() {
                match linker.relocate(slot, function, slots_of(&metadata), &imports) {
                    Ok(f) => {
                        retain(slot, metadata);
                        linker.image().functions.push(f);
                    }
                    Err(e) => link_error = Some(e),
                }
            }
            Ok(())
        },
    )?;
    if let Some(e) = link_error {
        return Err(e);
    }
    linker.define_data()?;
    if let Roots::All(Some(foreign)) = roots {
        linker.publish(foreign)?;
    }
    let program = Arc::try_unwrap(program).expect("the linker owns the program");
    Ok((program, index))
}

/// Data with a slot whose value or types are still to be written.
enum Data {
    Source(usize),
    Table(Vec<RTy>),
}

/// The slots of what one body refers to, in the order of its own tables.
pub(super) struct Imports {
    callees: Vec<usize>,
    tables: Vec<usize>,
}

/// Writes lowered functions into a program. The program is new, or one a
/// session linked before and nobody else reads by now.
pub(super) struct Linker<'a, 'p> {
    cx: &'a Cx<'p>,
    entries: Entries,
    index: &'a mut Index,
    program: &'a mut Arc<Program>,
    pub drawings: Option<&'a Drawings>,
    /// The types of data get their numbers after those of every function.
    data: Vec<(usize, Data)>,
    scanned: FxSet<usize>,
    /// The data of the program as it was that got another value.
    changed: std::collections::BTreeSet<usize>,
    statics: usize,
    /// The shared body behind each called member, by its trait, its position
    /// and the implementation.
    common: FxMap<(Name, usize, Name), Option<data::Common>>,
    /// Blocks made with their tables that no entry has needed yet.
    blocks: FxMap<(usize, Given), Block>,
    /// Whether shared bodies can have what they read through a table.
    fits: FxMap<(usize, Given), bool>,
}

impl<'a, 'p> Linker<'a, 'p> {
    pub fn new(
        cx: &'a Cx<'p>,
        entries: Entries,
        index: &'a mut Index,
        program: &'a mut Arc<Program>,
    ) -> Self {
        let statics = program.statics.len();
        Self {
            cx,
            entries,
            index,
            program,
            drawings: None,
            data: vec![],
            scanned: Default::default(),
            changed: Default::default(),
            statics,
            common: FxMap::default(),
            blocks: FxMap::default(),
            fits: FxMap::default(),
        }
    }

    /// The program, for writing. A revision that changes nothing keeps the
    /// allocation, and one that a reader still holds is copied first.
    pub fn image(&mut self) -> &mut Program {
        Arc::make_mut(self.program)
    }

    pub fn program(&self) -> &Program {
        self.program
    }

    /// The job for an instance that has no slot yet.
    pub fn job(&mut self, inst: &Instance) -> Option<Job> {
        let (slot, new) = self.index.slot(&inst.key);
        new.then(|| (slot, inst.clone()))
    }

    /// The job for the function that converts the result of the root `name`
    /// for foreign code, if it has one that has no slot yet.
    pub fn result_job(&mut self, cx: &Cx<'_>, name: &str, sig: &c::FnSig) -> Result<Option<Job>> {
        if cx.body(name).is_none() || !super::body::result::converts(cx, sig)? {
            return Ok(None);
        }
        let key = super::body::result::key(name, vec![], vec![]);
        Ok(self.job(&Instance::new(name, vec![], vec![], key)))
    }

    fn import(&mut self, inst: &Instance, pending: &mut Pending<Job>) -> usize {
        let (slot, new) = self.index.slot(&inst.key);
        if new {
            pending.push((slot, inst.clone()));
        }
        slot
    }

    fn reserve_data(&mut self, data: Data) -> usize {
        let slot = self.program.statics.len();
        self.image().statics.push(Static {
            name: String::new(),
            ty: TypeId(0),
            init: vec![],
            variants: vec![],
        });
        self.data.push((slot, data));
        slot
    }

    /// Leave nothing in the slot of a table that is gone. Nothing refers to
    /// it, but what it refers to may be gone too.
    pub fn vacate(&mut self, slot: usize) {
        let unit = self.node(Type::Unit);
        let program = self.image();
        program.statics[slot] = Static {
            name: String::new(),
            ty: unit,
            init: vec![Operand::Unit],
            variants: vec![],
        };
        program.generated_data.remove(&slot);
        self.changed.insert(slot);
    }

    fn family(&mut self, name: Name) -> Result<&mut Family> {
        use std::collections::hash_map::Entry;
        Ok(match self.index.families.entry(name) {
            Entry::Occupied(family) => family.into_mut(),
            Entry::Vacant(new) => new.insert(Family::new(self.cx, &name, self.entries)?),
        })
    }

    /// Function addresses in a made static are imports of the data, even
    /// when the only selected root is a reader of that static.
    pub fn callbacks(&mut self, id: usize, mut queue: impl FnMut(Job)) -> Result<()> {
        use c::Datum;
        let Datum::Run { x, .. } = &self.cx.statics[id].decl.init else {
            return Ok(());
        };
        if !self.scanned.insert(id) {
            return Ok(());
        }
        let mut todo = vec![x.as_ref()];
        while let Some(d) = todo.pop() {
            match d {
                Datum::Pointer { o } => {
                    if let c::Operand::FnAddr { g, .. } = o.as_ref() {
                        let sig = self
                            .cx
                            .signature(g)
                            .ok_or_else(|| unsupported("an unknown callback"))?;
                        let callback = Instance::root(g, &sig)
                            .ok_or_else(|| unsupported("a generic callback"))?;
                        if let Some(job) = self.job(&callback) {
                            queue(job)
                        }
                    }
                }
                Datum::Fields { xs } | Datum::Array { xs } | Datum::Variant { xs, .. } => {
                    todo.extend(xs.iter().rev())
                }
                Datum::Repeated { x } => todo.push(x),
                _ => {}
            }
        }
        Ok(())
    }

    /// Ask for what a body refers to.
    pub fn discover(&mut self, l: &LocalSlots, pending: &mut Pending<Job>) -> Result<Imports> {
        for data in &l.data {
            if let super::body::Data::Static(name) = data {
                self.callbacks(self.cx.static_ids[name.as_str()], |job| {
                    pending.push(job);
                })?;
            }
        }
        let callees = l.callees.iter().map(|i| self.import(i, pending)).collect();
        for (name, member) in &l.members {
            let family = self.family(*name)?;
            if std::mem::replace(&mut family.called[*member], true) {
                continue;
            }
            for table in family.tables.clone() {
                self.fill(table.slot, &table.members, *member, pending)?;
            }
        }
        let tables = (l.tables.iter().zip(&l.receivers))
            .map(|(at, receiver)| self.table(at, receiver, pending))
            .collect::<Result<_>>()?;
        Ok(Imports { callees, tables })
    }

    fn table(
        &mut self,
        at: &TableAt,
        receiver: &ClosedType,
        pending: &mut Pending<Job>,
    ) -> Result<usize> {
        let slot = self.table_slot(at, receiver, pending)?;
        let (Table::Members(b), t, evidence) = at else {
            return Ok(slot);
        };
        let decl = trait_decl(self.cx, &b.r#trait)?;
        if decl.assoc_bounds.is_empty() {
            return Ok(slot);
        }
        let Some((imp, si, ei)) = evidence.first().and_then(|e| self.cx.named_impl(e)) else {
            return Err(unsupported(
                "an associated bound without implementation evidence",
            ));
        };
        let sigma = std::iter::once(Name::new("Self"))
            .chain(decl.params.iter().copied())
            .zip(std::iter::once(t.clone()).chain(b.args.iter().cloned()))
            .collect();
        let first = self.program.statics[slot].init.len() - decl.assoc_bounds.len();
        for (i, (name, bound)) in decl.assoc_bounds.iter().enumerate() {
            let k = decl.assoc_bounds[..i]
                .iter()
                .filter(|(n, _)| n == name)
                .count();
            let ev = c::kernel::lookup(&imp.assoc_evidence, name.as_str())
                .and_then(|es| es.get(k))
                .and_then(|e| self.cx.subst_ev(&si, &ei, &imp.type_params, e))
                .ok_or_else(|| unsupported("missing evidence for an associated bound"))?;
            let recv = data::assoc_at(self.cx, b, t, evidence, name);
            let bound = super::bound_at(self.cx, bound, &[], &sigma, &vec![], &[]);
            let key = self.cx.closed_type(&recv, std::slice::from_ref(&ev))?;
            // A projected receiver uses one link. Do not recursively
            // materialize an unbounded family of further projections.
            let child = self.table_slot(
                &(Table::Members(bound.into()), recv, vec![ev].into()),
                &key,
                pending,
            )?;
            self.write(slot, first + i, Operand::Address(child));
        }
        Ok(slot)
    }

    fn table_slot(
        &mut self,
        at: &TableAt,
        receiver: &ClosedType,
        pending: &mut Pending<Job>,
    ) -> Result<usize> {
        let (table, _, evidence) = at;
        if let Some(found) = self.index.tables.get(receiver)
            && let Some(row) = found.iter().find(|row| row.table == *table)
        {
            return Ok(row.slot);
        }
        let drawing = match self.drawings.and_then(|made| made.take(table, receiver)) {
            Some(drawing) => drawing?,
            None => Drawing::new(self.cx, at, receiver)?,
        };
        let Drawing {
            symbol,
            recipe,
            blocks,
            fits,
        } = drawing;
        let entries = recipe.entries();
        let mut item = recipe.item;
        let slot = self.reserve_data(Data::Table(recipe.types));
        for (at, word) in item.init.iter_mut().enumerate() {
            match word {
                Operand::Function(i) if at >= entries => {
                    *i = self.import(&recipe.imports[*i - entries], pending);
                }
                Operand::Address(i) => *i = slot,
                _ => {}
            }
        }
        let program = self.image();
        program.statics[slot] = item;
        program.generated_data.insert(slot, symbol);
        // It can lead back to itself.
        let tabled = &mut self.index.tabled;
        tabled.add(&(receiver.clone(), slot), |each| {
            table.names(receiver, evidence, each)
        });
        let tables = self.index.tables.entry(receiver.clone()).or_default();
        tables.push(Row {
            table: table.clone(),
            slot,
            evidence: evidence.as_slice().into(),
            blocks: vec![],
        });
        let Some((members, _)) = recipe.members else {
            return Ok(slot);
        };
        for (given, block) in Given::ALL.into_iter().zip(blocks) {
            if let Some(block) = block {
                self.blocks.insert((slot, given), block);
            }
        }
        for (given, fits) in Given::ALL.into_iter().zip(fits) {
            if let Some(fits) = fits {
                self.fits.insert((slot, given), fits);
            }
        }
        let members = Arc::new(members);
        let table = TableOf {
            slot,
            members: members.clone(),
            implementation: members.implementation().map(Name::from),
        };
        let of = members.family();
        self.family(of)?.tables.push(table.clone());
        if let Some(behind) = &mut self.index.behind {
            note(self.cx, behind, &self.index.families[&of], &table);
        }
        for at in 0..entries {
            self.fill(slot, &members, at, pending)?;
        }
        Ok(slot)
    }

    /// Write the function for one member into a table, and what leads that
    /// function to its type arguments.
    fn fill(
        &mut self,
        slot: usize,
        members: &data::Members,
        at: usize,
        pending: &mut Pending<Job>,
    ) -> Result<()> {
        let trait_ = members.family();
        let family = self.family(trait_)?;
        let member = family.members[at];
        let entry = if family.called[at] {
            match self.common(slot, members, at, member) {
                Some(common) => {
                    if let Some(field) = common.field {
                        self.lead((slot, field), members, common.given, pending)?;
                    }
                    let entry = members.shared_entry(&member, common.function);
                    self.import(&entry, pending)
                }
                None => self.import(&members.entry(&member), pending),
            }
        } else if let Some(stub) = family.uncalled[at] {
            stub
        } else {
            let stub = self.import(&members.uncalled(&member), pending);
            self.family(trait_)?.uncalled[at] = Some(stub);
            stub
        };
        self.write(slot, at, Operand::Function(entry));
        Ok(())
    }

    fn write(&mut self, slot: usize, at: usize, word: Operand) {
        if self.program.statics[slot].init[at] == word {
            return;
        }
        self.image().statics[slot].init[at] = word;
        if slot < self.statics {
            self.changed.insert(slot);
        }
    }

    fn common(
        &mut self,
        slot: usize,
        members: &data::Members,
        at: usize,
        member: Name,
    ) -> Option<data::Common> {
        let implementation = members.implementation()?.into();
        let known = self.common.entry((members.family(), at, implementation));
        let known = *known.or_insert_with(|| members.common(self.cx, &member));
        known.filter(|common| {
            let fits = self.fits.entry((slot, common.given));
            *fits.or_insert_with(|| members.fits(self.cx, common.given))
        })
    }

    /// Have a table lead to these type arguments.
    fn lead(
        &mut self,
        (table, at): (usize, usize),
        members: &data::Members,
        given: Given,
        pending: &mut Pending<Job>,
    ) -> Result<()> {
        if self.program.statics[table].init[at] != Operand::Address(table) {
            return Ok(());
        }
        let block = match self.blocks.remove(&(table, given)) {
            Some(block) => block,
            None => Block::new(self.cx, members, given)?,
        };
        let storage = RTy::array(super::body::byte_ptr(), block.words.len() as u64);
        let slot = self.reserve_data(Data::Table(vec![storage]));
        self.write(table, at, Operand::Address(slot));
        let rows = self.index.tables.get_mut(members.receiver());
        let mut rows = rows.expect("the tables of a type").iter_mut();
        let row = rows.find(|row| row.slot == table).expect("a table");
        row.blocks.push(slot);
        let mut init = Vec::with_capacity(block.words.len());
        for (at, receiver) in &block.words {
            init.push(Operand::Address(self.table(at, receiver, pending)?));
        }
        let program = self.image();
        program.generated_data.insert(slot, block.symbol);
        program.statics[slot] = Static {
            name: block.name,
            ty: TypeId(0),
            init,
            variants: vec![],
        };
        Ok(())
    }

    /// Choose the entries of these functions again: whether each is shared
    /// is not as it was, or it takes other type arguments.
    pub fn rechoose(&mut self, functions: &FxSet<Name>, pending: &mut Pending<Job>) -> Result<()> {
        let (cx, families) = (self.cx, &self.index.families);
        let behind = self.index.behind.get_or_insert_with(|| {
            let mut behind = Behind::default();
            for family in families.values() {
                let mut seen = FxSet::default();
                for table in &family.tables {
                    if seen.insert(table.implementation) {
                        note(cx, &mut behind, family, table);
                    }
                }
            }
            behind
        });
        let mut again: FxMap<Name, FxSet<(Option<Name>, usize)>> = FxMap::default();
        for &(family, implementation, at) in
            functions.iter().filter_map(|f| behind.get(f)).flatten()
        {
            let members = again.entry(family).or_default();
            members.insert((implementation, at));
        }
        let mut chosen = Vec::new();
        for (family, members) in again {
            let Some(family) = families.get(&family) else {
                continue;
            };
            let places: FxSet<usize> = members.iter().map(|&(_, at)| at).collect();
            for table in &family.tables {
                for &at in &places {
                    let runs = |f: Name| functions.contains(&f);
                    let stands = family.called[at]
                        && members.contains(&(table.implementation, at))
                        && (table.members.runs(cx, &family.members[at])).is_some_and(runs);
                    if stands {
                        chosen.push((table.slot, table.members.clone(), at));
                    }
                }
            }
        }
        chosen.sort_unstable_by_key(|&(slot, _, at)| (slot, at));
        #[cfg(debug_assertions)]
        self.has_no_other(functions, &chosen);
        for (slot, members, at) in chosen {
            self.fill(slot, &members, at, pending)?;
        }
        Ok(())
    }

    #[cfg(debug_assertions)]
    fn has_no_other(&self, functions: &FxSet<Name>, chosen: &[(usize, Arc<data::Members>, usize)]) {
        for family in self.index.families.values() {
            for TableOf { slot, members, .. } in &family.tables {
                for (at, member) in family.members.iter().enumerate() {
                    let runs = members.runs(self.cx, member);
                    let stands = family.called[at] && runs.is_some_and(|f| functions.contains(&f));
                    let found = chosen.iter().any(|(s, _, a)| (s, *a) == (slot, at));
                    assert_eq!(stands, found, "the entry of {member} in table {slot}");
                }
            }
        }
    }

    /// The slot of a static, which it gets when something needs it.
    pub fn source(&mut self, id: usize) -> usize {
        let name = &self.cx.statics[id].decl.name;
        if let Some(&slot) = self.index.sources.get(name) {
            return slot;
        }
        let slot = self.reserve_data(Data::Source(id));
        self.index.sources.insert(name.clone(), slot);
        slot
    }

    /// Write the value of a static again. One without a slot gets it only if
    /// all statics are in the program (`whole`). A static that is gone keeps
    /// its slot, which nothing refers to.
    pub fn redefine(&mut self, name: &str, whole: bool) {
        let Some(&id) = self.cx.static_ids.get(name) else {
            return;
        };
        if !whole && !self.index.sources.contains_key(name) {
            return;
        }
        let slot = self.source(id);
        if slot < self.statics {
            self.data.push((slot, Data::Source(id)));
            self.changed.insert(slot);
        }
    }

    /// The function of `slot` with the program's numbers for its own ones.
    pub fn relocate(
        &mut self,
        slot: usize,
        mut f: Function,
        l: &LocalSlots,
        imports: &Imports,
    ) -> Result<Function> {
        if let Some(symbol) = l.generated_symbol
            && self.program.generated_symbols.get(&slot) != Some(&symbol)
        {
            self.image().generated_symbols.insert(slot, symbol);
        }
        if let Some(declared) = &l.imported
            && self.program.imported_instances.get(&slot) != Some(declared)
        {
            let imported = &mut self.image().imported_instances;
            imported.insert(slot, declared.clone());
        }
        if let Some(call) = &l.rust {
            let mut call = call.clone();
            for own in &mut call.own {
                // a type without bytes at run time is as one that is empty
                own.ty = self
                    .id(&l.types[own.ty.0])?
                    .unwrap_or(self.runtime(&RTy::unit())?);
            }
            self.image().rust_calls.insert(slot, call);
        }
        let data: Vec<_> = l
            .data
            .iter()
            .map(|item| match item {
                super::body::Data::Static(name) => self.source(self.cx.static_ids[name.as_str()]),
                super::body::Data::Table(k) => imports.tables[*k],
            })
            .collect();
        let types = l.types.iter().map(|t| self.id(t));
        let types = types.collect::<Result<Vec<_>>>()?;
        let globals = &self.program.types;
        let ty = |id: TypeId| -> Result<TypeId> {
            types[id.0].ok_or_else(|| unsupported("a logical type where a value is needed"))
        };
        f.result = ty(f.result)?;
        for local in &mut f.locals {
            local.ty = ty(local.ty)?;
        }
        for stmt in &mut f.statements {
            stmt.try_for_each_global_mut(|reference| -> Result<()> {
                match reference {
                    GlobalRef::Function(i) | GlobalRef::ForeignFn(i) => *i = imports.callees[*i],
                    GlobalRef::Static(i) => *i = data[*i],
                    GlobalRef::Type(t) => *t = ty(*t)?,
                    GlobalRef::Struct(i) => {
                        let Type::Struct(index) = globals[ty(TypeId(*i))?.0] else {
                            return Err(unsupported(
                                "a struct value of a type that is not a struct",
                            ));
                        };
                        *i = index;
                    }
                    GlobalRef::Enum(i) => {
                        let Type::Enum(index) = globals[ty(TypeId(*i))?.0] else {
                            return Err(unsupported("a variant of a type that is not an enum"));
                        };
                        *i = index;
                    }
                }
                Ok(())
            })?;
        }
        Ok(f)
    }

    /// Complete the new data, and that of the statics whose addresses it
    /// holds. The slots of older data that got another value and those of new
    /// data follow, in order.
    pub fn define_data(&mut self) -> Result<Vec<usize>> {
        let mut unfinished = std::collections::VecDeque::from(std::mem::take(&mut self.data));
        while let Some((slot, data)) = unfinished.pop_front() {
            let types = match data {
                Data::Table(types) => types,
                Data::Source(i) => {
                    let mut recipe = data::source(self.cx, &self.cx.statics[i])?;
                    for word in &mut recipe.item.init {
                        if let Operand::Function(f) = word {
                            *f = self
                                .index
                                .function(&recipe.imports[*f].key)
                                .ok_or_else(|| unsupported("a callback without a function slot"))?;
                        }
                        if let Operand::Address(held) = word {
                            *held = self.source(recipe.statics[*held]);
                        }
                    }
                    unfinished.extend(self.data.drain(..));
                    self.image().statics[slot] = recipe.item;
                    recipe.types
                }
            };
            let types = types
                .iter()
                .map(|t| self.runtime(t))
                .collect::<Result<Vec<_>>>()?;
            let item = &mut self.image().statics[slot];
            item.ty = types[item.ty.0];
            for word in &mut item.init {
                if let Operand::SizeOf(t)
                | Operand::AlignOf(t)
                | Operand::OffsetOf(t, _)
                | Operand::SpareOf(t, _)
                | Operand::EnumOf(t, _) = word
                {
                    *t = types[t.0];
                }
            }
        }
        let new = self.statics..self.program.statics.len();
        Ok(std::mem::take(&mut self.changed)
            .into_iter()
            .chain(new)
            .collect())
    }
}

/// A core type for a runtime type: what is needed to lay it out.
pub(super) fn runtime_type(t: &RTy) -> Ty {
    let all = |ts: &[RTy]| ts.iter().map(runtime_type).collect();
    match &**t {
        RTyKind::Int { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: false,
        },
        RTyKind::Size { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: true,
        },
        RTyKind::Bool => Ty::Bool,
        RTyKind::Char => Ty::Char,
        RTyKind::Float(w) => Ty::Float { width: *w },
        RTyKind::Ptr(t) => Ty::Ptr {
            target: Box::new(runtime_type(t)),
        },
        RTyKind::Static(t) => Ty::Static {
            target: Box::new(runtime_type(t)),
        },
        RTyKind::Array(t, n) => Ty::Array {
            elem: Box::new(runtime_type(t)),
            len: c::Len::Lit { n: *n },
        },
        RTyKind::Slice(t) => Ty::Slice {
            elem: Box::new(runtime_type(t)),
        },
        RTyKind::Str => Ty::Str,
        RTyKind::Tuple(ts) => Ty::tuple(all(ts)),
        RTyKind::Package(payload, groups) => Ty::Any {
            binders: groups
                .iter()
                .map(|group| {
                    (
                        group
                            .iter()
                            .map(|i| c::AnyBound(c::Name::new(i), List::new(), List::new()))
                            .collect(),
                        c::BinderMarks::default(),
                    )
                })
                .collect(),
            logicals: List::new(),
            body: Box::new(runtime_type(payload)),
        },
        RTyKind::Named { name, args, impls } => {
            let mut ty = Ty::Named {
                name: *name,
                args: all(args).into(),
                indices: List::new(),
                evidence: Default::default(),
            };
            if let Ty::Named { evidence, .. } = &mut ty {
                evidence.0 = super::ty::RImpl::list(impls).into();
            }
            ty
        }
        RTyKind::FnPtr(ps, r) | RTyKind::ExternFn(ps, r) => {
            let modes = ps.iter().map(|p| match p.0 {
                Mode::Value => c::Mode::Val,
                Mode::Shared => c::Mode::Shr,
                Mode::Mutable => c::Mode::Mut,
            });
            let modes = modes.collect();
            let params = ps.iter().map(|p| runtime_type(&p.1)).collect();
            let ret = Box::new(runtime_type(r));
            match &**t {
                RTyKind::ExternFn(..) => Ty::ExternFn { modes, params, ret },
                _ => Ty::FnPtr { modes, params, ret },
            }
        }
        RTyKind::Never => Ty::Never,
        RTyKind::Const(n) => Ty::Const {
            arg: c::Len::Lit { n: *n },
        },
        RTyKind::Erased => Ty::logical(c::LogicalTy::None),
        RTyKind::Table(_) | RTyKind::Record(_) | RTyKind::CResult(_) | RTyKind::CPayload(_) => {
            unreachable!("no type argument is a type that only erasure makes")
        }
    }
}

impl Linker<'_, '_> {
    /// The scalar types every backend may name, in a fixed order.
    fn scalars(&mut self) {
        self.node(Type::U32);
        self.node(Type::Bool);
        self.node(Type::Unit);
        self.node(Type::Char);
        for bits in [8, 16, 32, 64] {
            for signed in [false, true] {
                if bits != 32 || signed {
                    self.node(Type::Integer { bits, signed });
                }
            }
        }
    }

    fn node(&mut self, ty: Type) -> TypeId {
        if let Some(id) = self.index.nodes.get(&ty) {
            return *id;
        }
        let id = TypeId(self.program.types.len());
        self.image().types.push(ty.clone());
        self.index.nodes.insert(ty, id);
        id
    }

    fn publish(&mut self, foreign: &super::Foreign) -> Result<()> {
        let mut found = 0;
        for f in self.image().functions.iter_mut() {
            let source = f.name.strip_suffix(super::C_RESULT).unwrap_or(&f.name);
            if f.linkage == crate::Linkage::C
                && let Some(name) = foreign.functions.get(source)
            {
                f.linkage = crate::Linkage::Export(name.clone());
                found += 1;
            }
        }
        if found != foreign.functions.len() {
            return Err(unsupported(
                "an exported function without a runtime definition of C calling convention",
            ));
        }
        self.image().header = foreign.header.clone();
        for (name, export) in &foreign.structs {
            // Publication chooses the external name, never the layout.
            // Core files may supply this map independently of the source.
            let tagged = declared(&self.cx.p.enums, name);
            if !tagged.is_some_and(|e| e.tag.is_some())
                && !declared(&self.cx.p.structs, name)
                    .is_some_and(|s| s.c_abi && s.type_params.is_empty() && s.indices.is_empty())
            {
                return Err(unsupported(
                    "an exported layout without an extern declaration of its type",
                ));
            }
            let ty = RTyKind::Named {
                name: name.as_str().into(),
                args: vec![],
                impls: vec![],
            };
            let id = self.runtime(&ty.into())?;
            let linkage = match self.program.types[id.0] {
                Type::Struct(s) => &mut self.image().structs[s].linkage,
                Type::Enum(e) => &mut self.image().enums[e].linkage,
                _ => return Err(unsupported("an extern layout without a runtime type")),
            };
            *linkage = export
                .clone()
                .map_or(crate::Linkage::C, crate::Linkage::Export);
        }
        for (name, ty) in &foreign.aliases {
            let id = self.runtime(&self.cx.rty(ty)?)?;
            self.image().type_exports.push((name.to_string(), Some(id)));
        }
        Ok(())
    }

    fn runtime(&mut self, t: &RTy) -> Result<TypeId> {
        self.id(t)?
            .ok_or_else(|| unsupported("a logical type where a value is needed"))
    }

    /// Numbered fields in layout order for tuples and trait values.
    fn aggregate(&mut self, t: &RTy, parts: &[RTy]) -> Result<Option<TypeId>> {
        let s = self.program.structs.len();
        let id = self.reserve(t, Type::Struct(s));
        self.image().structs.push(Struct {
            name: t.to_string(),
            linkage: crate::Linkage::Internal,
            copy: false,
            discard: false,
            has_erased_fields: false,
            foreign: false,
            fields: vec![],
            align: None,
            shared_writes: false,
            numbers: vec![],
        });
        let mut fields = vec![];
        for (i, e) in parts.iter().enumerate() {
            if let Some(ty) = self.id(e)? {
                fields.push(Field {
                    name: i.to_string(),
                    ty,
                });
            }
        }
        let d = &mut self.image().structs[s];
        d.has_erased_fields = fields.len() != parts.len();
        d.fields = fields;
        Ok(Some(id))
    }

    /// The IR type of a runtime type; none for a logical one.
    fn id(&mut self, t: &RTy) -> Result<Option<TypeId>> {
        if let Some(id) = self.index.types.get(t) {
            return Ok(Some(*id));
        }
        let node = match &**t {
            RTyKind::Erased => return Ok(None),
            RTyKind::Size { bits, signed } => {
                return self.id(&RTy::int(*bits, *signed));
            }
            RTyKind::Int {
                bits: 32,
                signed: false,
            } => Type::U32,
            RTyKind::Int { bits, signed } => Type::Integer {
                bits: *bits,
                signed: *signed,
            },
            RTyKind::Bool => Type::Bool,
            RTyKind::Char => Type::Char,
            RTyKind::Float(w) => Type::Float(*w),
            RTyKind::Never => Type::Unit,
            RTyKind::ExternFn(..) => Type::ForeignFn,
            RTyKind::Const(_) => {
                return Err(unsupported("a const argument where a type is needed"));
            }
            RTyKind::Tuple(ts) if ts.is_empty() => Type::Unit,
            RTyKind::Ptr(e) => Type::Pointer(self.runtime(e)?),
            RTyKind::Static(e) => match **e {
                RTyKind::Slice(_) | RTyKind::Str => return self.id(e),
                // a value with no run-time part has the address of no bytes
                _ => {
                    let target = self.id(e)?.unwrap_or_else(|| self.node(Type::Unit));
                    Type::Pointer(target)
                }
            },
            RTyKind::Array(e, n) => Type::Array(self.runtime(e)?, *n),
            RTyKind::Slice(e) => Type::Slice(self.runtime(e)?),
            RTyKind::Str => Type::Slice(self.node(Type::Integer {
                bits: 8,
                signed: false,
            })),
            RTyKind::FnPtr(ps, r) => {
                let mut params = vec![];
                for (m, p) in ps {
                    match (m, &**p) {
                        (Mode::Value, _) => {
                            if let Some(id) = self.id(p)? {
                                params.push((Mode::Value, id));
                            }
                        }
                        (m, RTyKind::Tuple(es)) => {
                            // Match Fx::param for indirect calls too. A unit
                            // inside a tuple is itself a component.
                            let mut pending: Vec<_> = es.iter().rev().collect();
                            while let Some(e) = pending.pop() {
                                if *m == Mode::Shared
                                    && let RTyKind::Tuple(children) = &**e
                                    && !children.is_empty()
                                {
                                    pending.extend(children.iter().rev());
                                    continue;
                                }
                                if let Some(id) = self.id(e)? {
                                    params.push((*m, id));
                                }
                            }
                        }
                        (m, _) => {
                            if let Some(id) = self.id(p)? {
                                params.push((*m, id));
                            }
                        }
                    }
                }
                let ret = match self.id(r)? {
                    Some(id) => id,
                    None => self.node(Type::Unit),
                };
                Type::FnPtr(params, ret)
            }
            RTyKind::Tuple(ts) => return self.aggregate(t, ts),
            RTyKind::Package(payload, groups) => {
                let mut parts = vec![*payload];
                for group in groups {
                    parts.push(super::body::byte_ptr());
                    parts.extend(group.iter().map(|i| RTy::ptr(RTy::table(i))));
                }
                return self.aggregate(t, &parts);
            }
            RTyKind::Record(n) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.image().structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    foreign: false,
                    fields: vec![],
                    align: None,
                    shared_writes: false,
                    numbers: vec![],
                });
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::fn_ptr(
                    vec![(crate::Mode::Value, bp), (crate::Mode::Value, bp)],
                    RTy::unit(),
                ))?;
                let mut fields = vec![
                    Field {
                        name: "size".into(),
                        ty: word,
                    },
                    Field {
                        name: "align".into(),
                        ty: word,
                    },
                    Field {
                        name: "drop".into(),
                        ty: drop,
                    },
                ];
                for name in ["at", "bytes", "first", "last", "never", "integer"] {
                    fields.push(Field {
                        name: name.into(),
                        ty: self.runtime(&RTy::int(64, false))?,
                    });
                }
                if *n > 0 {
                    fields.push(Field {
                        name: "args".into(),
                        ty: self.runtime(&RTy::array(bp, *n as u64))?,
                    });
                }
                self.image().structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTyKind::CResult(of) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.image().structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::C,
                    copy: false,
                    discard: false,
                    has_erased_fields: false,
                    foreign: false,
                    shared_writes: false,
                    numbers: vec![],
                    fields: vec![],
                    align: None,
                });
                let mut fields = vec![Field {
                    name: "tag".into(),
                    ty: self.runtime(&RTy::int(8, false))?,
                }];
                if !super::body::result::payloads(self.cx, of)?.is_empty() {
                    fields.push(Field {
                        name: "payload".into(),
                        ty: self.runtime(&RTyKind::CPayload(*of).into())?,
                    });
                }
                self.image().structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTyKind::CPayload(of) => {
                let e = self.program.enums.len();
                let id = self.reserve(t, Type::Enum(e));
                self.image().enums.push(Enum {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    variants: vec![],
                    untagged: true,
                    tag: None,
                    tag_values: vec![],
                });
                let mut variants = vec![];
                for (name, held) in super::body::result::payloads(self.cx, of)? {
                    let ty = self.runtime(&super::body::result::seen(self.cx, held)?)?;
                    variants.push(Variant {
                        name,
                        fields: vec![ty],
                        never: false,
                    });
                }
                self.image().enums[e].variants = variants;
                return Ok(Some(id));
            }
            RTyKind::Table(r#trait) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.image().structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    foreign: false,
                    fields: vec![],
                    align: None,
                    shared_writes: false,
                    numbers: vec![],
                });
                let mut fields = vec![];
                for (i, (_, sig)) in runtime_members(self.cx, r#trait)?.into_iter().enumerate() {
                    let ty = self.runtime(&thunk_abi(self.cx, r#trait, sig)?)?;
                    fields.push(Field {
                        name: i.to_string(),
                        ty,
                    });
                }
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::fn_ptr(
                    vec![(crate::Mode::Value, bp), (crate::Mode::Value, bp)],
                    RTy::unit(),
                ))?;
                let spare = self.runtime(&RTy::int(64, false))?;
                for a in &trait_decl(self.cx, r#trait)?.assocs {
                    let record = [
                        ("size", word),
                        ("align", word),
                        ("drop", drop),
                        ("at", spare),
                        ("bytes", spare),
                        ("first", spare),
                        ("last", spare),
                        ("never", spare),
                        ("integer", spare),
                    ];
                    for (w, ty) in record {
                        fields.push(Field {
                            name: format!("{a}.{w}"),
                            ty,
                        });
                    }
                }
                let bytes = self.runtime(&bp)?;
                for name in ["implementation", "receiver"] {
                    fields.push(Field {
                        name: name.into(),
                        ty: bytes,
                    });
                }
                for i in 0..trait_decl(self.cx, r#trait)?.assoc_bounds.len() {
                    fields.push(Field {
                        name: format!("bound{i}"),
                        ty: bytes,
                    });
                }
                self.image().structs[s].fields = fields;
                return Ok(Some(id));
            }
            // the pointer is all of the struct that runs, and foreign code
            // sees no more (`foreign.own.cross`)
            RTyKind::Named { name, args, .. }
                if let [object] = &args[..]
                    && let Some(decl) = declared(&self.cx.p.structs, name)
                    && decl.owns_foreign() =>
            {
                Type::Pointer(self.runtime(object)?)
            }
            RTyKind::Named { name, .. } => {
                let ty = runtime_type(t);
                if let Ty::Named { args, .. } = &ty
                    && too_large(args)
                {
                    return Err(ever_larger(format!("{name} is used at ever larger types")));
                }
                if let Some(decl) = declared(&self.cx.p.structs, name) {
                    let foreign = decl.foreign;
                    let s = self.program.structs.len();
                    let id = self.reserve(t, Type::Struct(s));
                    let align = self.cx.declared_align(&ty);
                    let shared_writes = decl.cell.is_some() || self.cx.static_mut_of(&ty).is_some();
                    self.image().structs.push(Struct {
                        name: t.to_string(),
                        // A checked C layout survives direct Core erasure.
                        // Publication may additionally give it an export name.
                        linkage: if decl.c_abi {
                            crate::Linkage::C
                        } else {
                            crate::Linkage::Internal
                        },
                        copy: decl.copy,
                        discard: decl.plain,
                        has_erased_fields: false,
                        foreign,
                        fields: vec![],
                        align,
                        shared_writes,
                        numbers: vec![],
                    });
                    if foreign {
                        let byte = self.id(&RTy::int(8, false))?;
                        self.image().structs[s].fields = byte
                            .map(|ty| Field {
                                name: "byte".into(),
                                ty,
                            })
                            .into_iter()
                            .collect();
                        return Ok(Some(id));
                    }
                    if let Some(rust) = self.cx.rust.filter(|r| r.rooms.contains(&**name)) {
                        let RTyKind::Named { args, .. } = &**t else {
                            unreachable!("a struct has a name")
                        };
                        let known = rust.sizes.get(&t.to_string()).copied();
                        let (size, align) = known.unwrap_or((0, 1));
                        let bytes = RTy::array(RTy::int(8, false), size);
                        let ty = self.runtime(&bytes)?;
                        let mut own = vec![];
                        let arguments = super::body::rust::arguments(self.cx, args, &mut own);
                        let own = own.iter().map(|t| {
                            Ok(crate::RustType {
                                name: t.to_string(),
                                ty: self.id(t)?.unwrap_or(self.runtime(&RTy::unit())?),
                                copy: self.cx.plain(&runtime_type(t)),
                                cell: self.cx.holds_cell(&runtime_type(t)),
                            })
                        });
                        let own = own.collect::<Result<Vec<_>>>()?;
                        let program = self.image();
                        program.structs[s].align = Some(align);
                        program.structs[s].fields = vec![Field {
                            name: "bytes".into(),
                            ty,
                        }];
                        program.rust_rooms.push(crate::RustRoom {
                            shown: t.to_string(),
                            name: name.to_string(),
                            arguments,
                            own,
                            size,
                            align,
                        });
                        return Ok(Some(id));
                    }
                    let decl_fields = self.cx.struct_fields(&ty)?;
                    let (mut fields, mut numbers) = (vec![], vec![]);
                    for (f, ft) in &decl_fields {
                        let rt = self.cx.rty(ft)?;
                        let bounds = self.cx.bounded_number(decl, &ty, f, ft);
                        if let Some(ty) = self.id(&rt)? {
                            match bounds {
                                c::conditions::Read::Nothing => {}
                                c::conditions::Read::Spare(s) => {
                                    numbers.push((fields.len(), s.map(|s| (s.first, s.last))));
                                }
                                c::conditions::Read::Open => {
                                    return Err(unsupported("an unsubstituted type parameter"));
                                }
                            }
                            fields.push(Field {
                                name: f.to_string(),
                                ty,
                            });
                        }
                    }
                    let d = &mut self.image().structs[s];
                    d.has_erased_fields = fields.len() != decl_fields.len();
                    d.fields = fields;
                    d.numbers = numbers;
                    return Ok(Some(id));
                }
                let e = self.program.enums.len();
                let id = self.reserve(t, Type::Enum(e));
                let decl = declared(&self.cx.p.enums, name);
                let tag = decl.and_then(|d| d.tag.as_ref());
                let tag_values = decl.map(|d| d.tag_values.clone()).unwrap_or_default();
                self.image().enums.push(Enum {
                    name: t.to_string(),
                    linkage: match tag {
                        Some(_) => crate::Linkage::C,
                        None => crate::Linkage::Internal,
                    },
                    variants: vec![],
                    untagged: decl.is_some_and(|d| d.union),
                    tag: None,
                    tag_values,
                });
                if let Some(tag) = tag {
                    let tag = self.runtime(&self.cx.rty(tag)?)?;
                    self.image().enums[e].tag = Some(tag);
                }
                let mut variants = vec![];
                for (v, payload) in self.cx.enum_variants(&ty)? {
                    let mut fields = vec![];
                    for ft in &payload {
                        let rt = self.cx.rty(ft)?;
                        fields.extend(self.id(&rt)?);
                    }
                    let never = self.cx.any_never(&payload)?;
                    variants.push(Variant {
                        name: v,
                        fields,
                        never,
                    });
                }
                self.image().enums[e].variants = variants;
                return Ok(Some(id));
            }
        };
        let id = self.node(node);
        self.index.set(t, id);
        Ok(Some(id))
    }

    /// Give a struct or enum its type before its fields, which may point
    /// back to it.
    fn reserve(&mut self, t: &RTy, node: Type) -> TypeId {
        let id = self.node(node);
        self.index.set(t, id);
        id
    }
}

pub(crate) fn mode(m: c::Mode) -> Mode {
    match m {
        c::Mode::Val => Mode::Value,
        c::Mode::Shr => Mode::Shared,
        c::Mode::Mut => Mode::Mutable,
    }
}
/// The deepest type argument that a declared type may take, and the most
/// types one may be made of. A struct that holds itself at ever larger types
/// has no end. The type checker rejects it (`gen.recursion`), but Core does
/// not, so erasure stops here. The depth alone is no bound: `(T, T)` doubles
/// a type and nests it only once more.
const ARGUMENT_DEPTH: usize = 128;
const ARGUMENT_SIZE: usize = 1 << 16;

/// Whether a type argument is over either limit. It visits no more types
/// than the limits allow.
pub(super) fn too_large(args: &[Ty]) -> bool {
    /// Whether `t` is within `depth`, taking the types it is made of from
    /// `size`.
    fn fits(t: &Ty, depth: usize, size: &mut usize) -> bool {
        if depth == 0 || *size == 0 {
            return false;
        }
        *size -= 1;
        let mut part = |t: &Ty| fits(t, depth - 1, size);
        match t {
            Ty::Ptr { target } | Ty::Static { target } => part(target),
            Ty::Any { body, .. } => part(body),
            Ty::Array { elem, .. } | Ty::Slice { elem } => part(elem),
            Ty::Tuple { elems, .. } => elems.iter().all(part),
            Ty::Named { args, .. } | Ty::Assoc { args, .. } => args.iter().all(part),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                part(ret) && params.iter().all(part)
            }
            _ => true,
        }
    }
    args.iter()
        .any(|t| !fits(t, ARGUMENT_DEPTH, &mut { ARGUMENT_SIZE }))
}

/// The error of a program with a declared type at ever larger types.
fn ever_larger(what: String) -> crate::Error {
    crate::Error {
        kind: crate::ErrorKind::Unsupported,
        function: None,
        message: format!("{what}, so it cannot be compiled once per type"),
        path: vec![],
    }
}

#[test]
fn type_arguments_are_bounded_in_depth_and_in_size() {
    let nested = |n, grow: fn(Ty) -> Ty| [(0..n).fold(Ty::Bool, |t, _| grow(t))];
    let slice = |t| Ty::Slice { elem: Box::new(t) };
    assert!(!too_large(&nested(ARGUMENT_DEPTH - 1, slice)));
    assert!(too_large(&nested(ARGUMENT_DEPTH, slice)));
    // A pair of pairs: 2^n values under 2^n - 1 pairs.
    let pair = |t: Ty| Ty::tuple(vec![t.clone(), t]);
    assert!(!too_large(&nested(15, pair)));
    assert!(too_large(&nested(16, pair)));
}
