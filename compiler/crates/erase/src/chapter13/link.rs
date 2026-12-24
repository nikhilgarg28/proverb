//! Lower runtime instances against a sealed revision. The publisher
//! assigns dense IDs in discovery order and immediately queues new
//! callees and table entries. No worker waits on another instance.
//! This preserves the breadth-first IDs of the serial collector.

use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::{self as c, Ty};
use proverb_core::intern::{FxMap, FxSet, hash_of};
use proverb_work::Pending;
use std::collections::HashSet;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex};

use super::body::{LocalSlots, Lowered, lower, thunk_abi};
use super::data;
use super::mentions::Mentions;
use super::ty::RTy;
use super::{
    Compile, Cx, Entries, Instance, InstanceKey, Policy, Table, runtime_members, trait_decl,
    unsupported,
};
use crate::Result;
use crate::ir::*;

pub(super) fn shard(inst: &Instance) -> u8 {
    (hash_of(&inst.key) >> 56) as u8
}

pub(super) fn lower_one(cx: &Cx<'_>, policy: Policy, inst: &Instance) -> Result<Lowered> {
    let shared = !inst.types.is_empty()
        && matches!(inst.key, InstanceKey::Function { .. })
        && policy.specialization.compile(cx, &inst.name) == Compile::Shared;
    let mut item = lower(cx, inst, shared).map_err(|mut e| {
        e.function = Some(inst.name.clone());
        e
    })?;
    if item
        .slots
        .callees
        .iter()
        .any(|callee| callee.types.iter().any(|t| ty_depth(t) > INSTANCE_DEPTH))
    {
        return Err(unbounded(&inst.name));
    }
    let slots = &mut item.slots;
    slots.receivers = (slots.tables.iter())
        .map(|(_, t)| cx.rty(t))
        .collect::<Result<_>>()?;
    if !matches!(&inst.key, InstanceKey::Function { arguments, .. } if arguments.is_empty()) {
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
    link_roots(cx, Roots::All(foreign), policy, threads.into())
}

/// A program linked once. Nothing extends it later.
pub(super) fn link_roots(
    cx: &Cx<'_>,
    roots: Roots<'_>,
    policy: Policy,
    plan: c::check::BodySchedule<'_>,
) -> Result<Program> {
    link_with(
        cx,
        (roots, policy.entries),
        plan,
        |_| None,
        |inst| lower_one(cx, policy, &inst).map(Lowered::into_parts),
        |slots| slots,
        |_, _| {},
    )
    .map(|(program, _)| program)
}

#[derive(Clone, Copy)]
pub(super) enum Roots<'a> {
    All(Option<&'a super::Foreign>),
    Client(usize),
    Selected(&'a [Instance]),
}

/// A function to lower, and the slot that calls of it already use.
pub(super) type Job = (usize, Instance);

/// Every table made for one receiver, with its data slot.
type Tables = Vec<(Table, usize)>;

/// What the numbers of a linked program stand for. A session keeps it with
/// the program, and a later revision extends both: a number keeps its
/// meaning for as long as something can refer to it.
#[derive(Default)]
pub(super) struct Index {
    types: FxMap<RTy, TypeId>,
    typed: Mentions<RTy>,
    nodes: FxMap<Type, TypeId>,
    functions: FxMap<InstanceKey, usize>,
    /// The function slots given out so far, vacant ones included.
    slots: usize,
    vacant: Vec<usize>,
    /// The slot of each runtime static by name, once it has one.
    sources: FxMap<String, usize>,
    // Compare complete bounds within a receiver's bucket. Printed names
    // omit logical indices and are not evidence of equal declarations.
    tables: FxMap<RTy, Tables>,
    /// Each table by its receiver and data slot.
    tabled: Mentions<(RTy, usize)>,
    families: FxMap<String, Family>,
}

impl Index {
    pub fn function(&self, key: &InstanceKey) -> Option<usize> {
        self.functions.get(key).copied()
    }

    fn set(&mut self, t: &RTy, id: TypeId) {
        self.types.insert(t.clone(), id);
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
    pub fn remove(&mut self, key: &InstanceKey) {
        self.functions.remove(key);
        if let InstanceKey::Uncalled { r#trait, member } = key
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
            self.families.remove(name);
        }
        let mut slots = vec![];
        for row in self.tabled.of(names) {
            let (receiver, slot) = &row;
            let tables = self.tables.get_mut(receiver).expect("the tables of a type");
            let at = tables.iter().position(|(_, other)| other == slot);
            let (table, _) = tables.swap_remove(at.expect("the table of a slot"));
            if tables.is_empty() {
                self.tables.remove(receiver);
            }
            self.tabled.remove(&row, |each| table.names(receiver, each));
            if let Table::Members(bound) = &table
                && let Some(family) = self.families.get_mut(&bound.r#trait)
            {
                family.tables.retain(|(other, _)| other != slot);
            }
            slots.push(*slot);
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
            for (table, slot) in tables {
                slots.insert(slot);
                assert!(!any(names, |each| table.names(receiver, each)), "{table:?}");
            }
        }
        for (name, family) in &self.families {
            assert!(!names.contains(name), "{name}");
            let mut tables = family.tables.iter();
            assert!(tables.all(|(slot, _)| slots.contains(slot)), "{name}");
        }
    }

    /// Let later functions have these slots. A caller is linked again only
    /// if its own instructions change, so a slot must not pass from one
    /// function to another within one revision.
    pub fn reuse(&mut self, slots: impl IntoIterator<Item = usize>) {
        self.vacant.extend(slots);
    }

    /// The slot of the function `key`, and whether it is a new one.
    fn slot(&mut self, key: &InstanceKey) -> (usize, bool) {
        if let Some(slot) = self.function(key) {
            return (slot, false);
        }
        let slot = self.vacant.pop().unwrap_or_else(|| {
            self.slots += 1;
            self.slots - 1
        });
        self.functions.insert(key.clone(), slot);
        (slot, true)
    }
}

/// Numbers that nothing may refer to any more.
#[derive(Default)]
pub(super) struct Forgotten {
    pub tables: Vec<usize>,
    pub types: HashSet<TypeId>,
}

/// The member tables of one trait. A table's entry for a member is lowered
/// once some reachable body calls that member through a table, in whichever
/// order the two are met.
struct Family {
    members: Vec<String>,
    called: Vec<bool>,
    /// The function that stands for each member that is not called, once a
    /// table has it.
    uncalled: Vec<Option<usize>>,
    /// The data slot of each of its tables, and how to name its entries.
    tables: Vec<(usize, data::Members)>,
}

impl Family {
    fn new(cx: &Cx<'_>, name: &str, entries: Entries) -> Result<Self> {
        let members: Vec<_> = runtime_members(cx, name)?
            .into_iter()
            .map(|(member, _)| member.clone())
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
}

impl Drawing {
    fn new(cx: &Cx<'_>, table: &Table, t: &Ty, rt: &RTy) -> Result<Self> {
        let key = match table {
            Table::Record => super::DataKey::Record(rt.clone()),
            Table::Members(b) => super::DataKey::members(cx.st, rt.clone(), b)?,
        };
        Ok(Self {
            symbol: key.symbol(),
            recipe: data::table(cx, table, t, rt.clone())?,
        })
    }
}

/// The tables that the bodies of a program refer to, each made once by the
/// first worker that lowers such a body. The collector is a single thread,
/// and all it has to do then is to give them slots.
#[derive(Default)]
struct Drawings(Mutex<FxMap<RTy, Vec<(Table, Slot)>>>);

/// Locked until the table is made.
type Slot = Arc<Mutex<Option<Result<Drawing>>>>;

impl Drawings {
    fn make(&self, cx: &Cx<'_>, l: &LocalSlots) {
        for ((table, t), rt) in l.tables.iter().zip(&l.receivers) {
            let slot = Slot::default();
            let mut value = slot.lock().unwrap();
            {
                let mut made = self.0.lock().unwrap();
                if !made.contains_key(rt) {
                    made.insert(rt.clone(), vec![]);
                }
                let made = made.get_mut(rt).expect("a receiver");
                if made.iter().any(|(other, _)| other == table) {
                    continue;
                }
                made.push((table.clone(), slot.clone()));
            }
            *value = Some(Drawing::new(cx, table, t, rt));
        }
    }

    fn take(&self, table: &Table, rt: &RTy) -> Option<Result<Drawing>> {
        let slot = {
            let made = self.0.lock().unwrap();
            let (_, slot) = made.get(rt)?.iter().find(|(other, _)| other == table)?;
            slot.clone()
        };
        slot.lock().unwrap().take()
    }
}

/// Equal values get the same number, on whichever threads they are met. The
/// numbers are dense, but which value has which depends on the threads.
struct Numbers<T> {
    shards: [Mutex<FxMap<T, u32>>; 16],
    next: AtomicU32,
}

impl<T> Default for Numbers<T> {
    fn default() -> Self {
        Self {
            shards: Default::default(),
            next: AtomicU32::new(0),
        }
    }
}

impl<T: Clone + Eq + std::hash::Hash> Numbers<T> {
    fn of(&self, value: &T) -> u32 {
        let shard = (hash_of(value) >> 60) as usize;
        let mut shard = self.shards[shard].lock().unwrap();
        if let Some(&number) = shard.get(value) {
            return number;
        }
        let number = self.next.fetch_add(1, Ordering::Relaxed);
        shard.insert(value.clone(), number);
        number
    }
}

/// What the workers of one pass share. The collector is a single thread, so
/// they do all that does not depend on the order of the bodies: they make
/// the tables, and compare types and functions with those of other bodies.
#[derive(Default)]
struct Shared {
    drawings: Drawings,
    types: Numbers<RTy>,
    functions: Numbers<InstanceKey>,
}

/// The numbers of what one body refers to, in the order of its own tables.
pub(super) struct Numbered {
    types: Vec<u32>,
    callees: Vec<u32>,
}

impl Shared {
    fn prepare(&self, cx: &Cx<'_>, l: &LocalSlots) -> Numbered {
        self.drawings.make(cx, l);
        let types = l.types.iter().map(|t| self.types.of(t));
        let callees = l.callees.iter().map(|f| self.functions.of(&f.key));
        Numbered {
            types: types.collect(),
            callees: callees.collect(),
        }
    }
}

/// What the collector found for each number so far.
struct Found<T>(Vec<Option<T>>);

impl<T: Copy> Found<T> {
    fn get(&self, number: u32) -> Option<T> {
        self.0.get(number as usize).copied().flatten()
    }

    fn set(&mut self, number: u32, value: T) {
        let at = number as usize;
        if self.0.len() <= at {
            self.0.resize(at + 1, None);
        }
        self.0[at] = Some(value);
    }
}

/// The collector determines discovery, relocation and diagnostic order.
/// One-shot producers move their function and slots here. Live producers
/// replay hits in place and lend the slots from the retained entry.
pub(super) fn link_with<M: Send>(
    cx: &Cx<'_>,
    (roots, entries): (Roots<'_>, Entries),
    plan: c::check::BodySchedule<'_>,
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
    let shared = Shared::default();
    let alone = proverb_work::workers(plan.schedule.threads) == 1;
    let mut linker = Linker::new(cx, entries, &mut index, &mut program);
    linker.drawings = Some(&shared.drawings);
    linker.scalars();
    let mut jobs = vec![];
    if let Roots::Selected(selected) = roots {
        for root in selected {
            jobs.extend(linker.job(root));
        }
    } else {
        let start = match roots {
            Roots::Client(n) => n,
            _ => 0,
        };
        // Skip before indexing. Iterating through a mapped prefix decodes every signature.
        for i in start..cx.p.fns.len() {
            let (name, sig) = &cx.p.fns[i];
            let Some(root) = Instance::root(name, sig) else {
                continue;
            };
            let Some(job) = linker.job(&root) else {
                return Err(unsupported("two functions of one name"));
            };
            jobs.push(job);
        }
        // Batch linking reserves all source statics in declaration order.
        for i in 0..cx.statics.len() {
            linker.source(i);
        }
    }
    // Preserve diagnostic precedence. Discovery failures precede any
    // relocation failure, even as we overlap the two.
    let mut link_error = None;
    plan.schedule.discover_with_replay(
        jobs.into_iter(),
        |(_, inst)| shard(inst),
        |(_, inst)| inst.key.scheduling_key(plan),
        |(_, inst)| Some(replay(inst)?.map(|(function, metadata)| (function, metadata, None))),
        |(_, inst)| {
            let (function, metadata) = produce(inst)?;
            let numbered = (!alone).then(|| shared.prepare(cx, slots_of(&metadata)));
            Ok((function, metadata, numbered))
        },
        |slot, result, pending| {
            let (function, metadata, numbered) = result?;
            let numbered = numbered.as_ref();
            let imports = linker.discover(slots_of(&metadata), numbered, pending)?;
            if link_error.is_none() {
                match linker.relocate(slot, function, slots_of(&metadata), numbered, &imports) {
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
    drawings: Option<&'a Drawings>,
    numbered_types: Found<Option<TypeId>>,
    numbered_functions: Found<usize>,
    /// The types of data get their numbers after those of every function.
    data: Vec<(usize, Data)>,
    /// The data of the program as it was that got another value.
    changed: std::collections::BTreeSet<usize>,
    statics: usize,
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
            numbered_types: Found(vec![]),
            numbered_functions: Found(vec![]),
            data: vec![],
            changed: Default::default(),
            statics,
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
        };
        program.generated_data.remove(&slot);
        self.changed.insert(slot);
    }

    fn family(&mut self, name: &str) -> Result<&mut Family> {
        if !self.index.families.contains_key(name) {
            let family = Family::new(self.cx, name, self.entries)?;
            self.index.families.insert(name.into(), family);
        }
        Ok(self.index.families.get_mut(name).expect("a family"))
    }

    /// Ask for what a body refers to.
    pub fn discover(
        &mut self,
        l: &LocalSlots,
        numbered: Option<&Numbered>,
        pending: &mut Pending<Job>,
    ) -> Result<Imports> {
        let callees = match numbered {
            None => l.callees.iter().map(|i| self.import(i, pending)).collect(),
            Some(numbered) => (l.callees.iter().zip(&numbered.callees))
                .map(|(callee, &number)| {
                    self.numbered_functions.get(number).unwrap_or_else(|| {
                        let slot = self.import(callee, pending);
                        self.numbered_functions.set(number, slot);
                        slot
                    })
                })
                .collect(),
        };
        for (name, member) in &l.members {
            let family = self.family(name)?;
            if std::mem::replace(&mut family.called[*member], true) {
                continue;
            }
            let called = &family.members[*member];
            let tables: Vec<_> = family
                .tables
                .iter()
                .map(|(slot, table)| (*slot, table.entry(called)))
                .collect();
            for (slot, entry) in tables {
                let entry = self.import(&entry, pending);
                self.image().statics[slot].init[*member] = Operand::Function(entry);
                if slot < self.statics {
                    self.changed.insert(slot);
                }
            }
        }
        let tables = (l.tables.iter().zip(&l.receivers))
            .map(|((table, t), rt)| self.table(table, t, rt, pending))
            .collect::<Result<_>>()?;
        Ok(Imports { callees, tables })
    }

    fn table(
        &mut self,
        table: &Table,
        t: &Ty,
        rt: &RTy,
        pending: &mut Pending<Job>,
    ) -> Result<usize> {
        if let Some(found) = self.index.tables.get(rt)
            && let Some((_, slot)) = found.iter().find(|(b, _)| b == table)
        {
            return Ok(*slot);
        }
        let drawing = match self.drawings.and_then(|made| made.take(table, rt)) {
            Some(drawing) => drawing?,
            None => Drawing::new(self.cx, table, t, rt)?,
        };
        let Drawing { symbol, recipe } = drawing;
        let entries = recipe.entries();
        let mut item = recipe.item;
        for (at, word) in item.init.iter_mut().enumerate() {
            let Operand::Function(i) = word else { continue };
            *i = match &recipe.members {
                Some((members, _)) if at < entries => self.entry(members, at, pending)?,
                _ => self.import(&recipe.imports[*i - entries], pending),
            };
        }
        let slot = self.reserve_data(Data::Table(recipe.types));
        let program = self.image();
        program.statics[slot] = item;
        program.generated_data.insert(slot, symbol);
        if let Some((members, _)) = recipe.members {
            let family = self.family(members.family())?;
            family.tables.push((slot, members));
        }
        let (tabled, row) = (&mut self.index.tabled, (rt.clone(), slot));
        tabled.add(&row, |each| table.names(rt, each));
        let row = (table.clone(), slot);
        match self.index.tables.get_mut(rt) {
            Some(tables) => tables.push(row),
            None => {
                self.index.tables.insert(rt.clone(), vec![row]);
            }
        }
        Ok(slot)
    }

    /// The function for one member in a new table.
    fn entry(
        &mut self,
        members: &data::Members,
        at: usize,
        pending: &mut Pending<Job>,
    ) -> Result<usize> {
        let family = self.family(members.family())?;
        if family.called[at] {
            let entry = members.entry(&family.members[at]);
            return Ok(self.import(&entry, pending));
        }
        if let Some(slot) = family.uncalled[at] {
            return Ok(slot);
        }
        let stub = members.uncalled(&family.members[at]);
        let slot = self.import(&stub, pending);
        self.family(members.family())?.uncalled[at] = Some(slot);
        Ok(slot)
    }

    fn source(&mut self, id: usize) -> usize {
        let name = &self.cx.statics[id].decl.name;
        if let Some(&slot) = self.index.sources.get(name) {
            return slot;
        }
        let slot = self.reserve_data(Data::Source(id));
        self.index.sources.insert(name.clone(), slot);
        slot
    }

    /// Write the value of a static again, or give a new one its slot. A
    /// static that is gone keeps its slot, which nothing refers to.
    pub fn redefine(&mut self, name: &str) {
        let Some(&id) = self.cx.static_ids.get(name) else {
            return;
        };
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
        numbered: Option<&Numbered>,
        imports: &Imports,
    ) -> Result<Function> {
        if let Some(symbol) = l.generated_symbol
            && self.program.generated_symbols.get(&slot) != Some(&symbol)
        {
            self.image().generated_symbols.insert(slot, symbol);
        }
        let data: Vec<_> = l
            .data
            .iter()
            .map(|item| match item {
                super::body::Data::Static(name) => self.source(self.cx.static_ids[name.as_str()]),
                super::body::Data::Table(k) => imports.tables[*k],
            })
            .collect();
        let types = match numbered {
            None => l.types.iter().map(|t| self.id(t)).collect(),
            Some(numbered) => (l.types.iter().zip(&numbered.types))
                .map(|(t, &number)| {
                    if let Some(id) = self.numbered_types.get(number) {
                        return Ok(id);
                    }
                    let id = self.id(t)?;
                    self.numbered_types.set(number, id);
                    Ok(id)
                })
                .collect::<Result<Vec<_>>>(),
        }?;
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
                    GlobalRef::Function(i) => *i = imports.callees[*i],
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

    /// Complete the new data. The slots of older data that got another
    /// value and those of new data follow, in order.
    pub fn define_data(&mut self) -> Result<Vec<usize>> {
        for (slot, data) in std::mem::take(&mut self.data) {
            let types = match data {
                Data::Table(types) => types,
                Data::Source(i) => {
                    let recipe = data::source(&self.cx.statics[i])?;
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
                if let Operand::SizeOf(t) | Operand::AlignOf(t) = word {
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
fn to_ty(t: &RTy) -> Ty {
    let all = |ts: &[RTy]| ts.iter().map(to_ty).collect();
    match t {
        RTy::Int { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: false,
        },
        RTy::Size { bits, signed } => Ty::Int {
            width: *bits,
            signed: *signed,
            size: true,
        },
        RTy::Bool => Ty::Bool,
        RTy::Char => Ty::Char,
        RTy::Float(w) => Ty::Float { width: *w },
        RTy::Ptr(t) => Ty::Ptr {
            target: Box::new(to_ty(t)),
        },
        RTy::Array(t, n) => Ty::Array {
            elem: Box::new(to_ty(t)),
            len: c::Len::Lit { n: *n },
        },
        RTy::Slice(t) => Ty::Slice {
            elem: Box::new(to_ty(t)),
        },
        RTy::Str => Ty::Str,
        RTy::Tuple(ts) => Ty::tuple(all(ts)),
        RTy::Package(payload, groups) => Ty::Any {
            binders: groups
                .iter()
                .map(|group| (group.iter().map(|i| (i.clone(), vec![])).collect(), false))
                .collect(),
            logicals: vec![],
            body: Box::new(to_ty(payload)),
        },
        RTy::Named { name, args } => Ty::Named {
            name: name.clone(),
            args: all(args),
            indices: vec![],
        },
        RTy::FnPtr(ps, r) => Ty::FnPtr {
            modes: ps
                .iter()
                .map(|p| match p.0 {
                    Mode::Value => c::Mode::Val,
                    Mode::Shared => c::Mode::Shr,
                    Mode::Mutable => c::Mode::Mut,
                })
                .collect(),
            params: ps.iter().map(|p| to_ty(&p.1)).collect(),
            ret: Box::new(to_ty(r)),
        },
        RTy::Never => Ty::Never,
        RTy::Erased => Ty::Logical {
            ty: c::LogicalTy::None,
        },
        RTy::Table(_) | RTy::Record(_) => {
            unreachable!("a member table or a record is no type argument")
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
            if let Some(name) = foreign.functions.get(&f.name) {
                if f.linkage != crate::Linkage::C {
                    return Err(unsupported(
                        "an exported function without C calling convention",
                    ));
                }
                f.linkage = crate::Linkage::Export(name.clone());
                found += 1;
            }
        }
        if found != foreign.functions.len() {
            return Err(unsupported(
                "an exported function without a runtime definition",
            ));
        }
        for (name, export) in &foreign.structs {
            // Publication chooses the external name, never the layout.
            // Core files may supply this map independently of the source.
            if !declared(&self.cx.p.structs, name)
                .is_some_and(|s| s.c_abi && s.type_params.is_empty() && s.indices.is_empty())
            {
                return Err(unsupported(
                    "an exported layout without an extern struct declaration",
                ));
            }
            let id = self.runtime(&RTy::Named {
                name: name.clone(),
                args: vec![],
            })?;
            let Type::Struct(s) = self.program.types[id.0] else {
                return Err(unsupported("an extern layout without a runtime struct"));
            };
            self.image().structs[s].linkage = export
                .clone()
                .map_or(crate::Linkage::C, crate::Linkage::Export);
        }
        for (name, ty) in &foreign.aliases {
            let id = self.runtime(&self.cx.rty(ty)?)?;
            self.image().type_exports.push((name.clone(), Some(id)));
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
            fields: vec![],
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
        let node = match t {
            RTy::Erased => return Ok(None),
            RTy::Size { bits, signed } => {
                return self.id(&RTy::Int {
                    bits: *bits,
                    signed: *signed,
                });
            }
            RTy::Int {
                bits: 32,
                signed: false,
            } => Type::U32,
            RTy::Int { bits, signed } => Type::Integer {
                bits: *bits,
                signed: *signed,
            },
            RTy::Bool => Type::Bool,
            RTy::Char => Type::Char,
            RTy::Float(w) => Type::Float(*w),
            RTy::Never => Type::Unit,
            RTy::Tuple(ts) if ts.is_empty() => Type::Unit,
            RTy::Ptr(e) => Type::Pointer(self.runtime(e)?),
            RTy::Array(e, n) => Type::Array(self.runtime(e)?, *n),
            RTy::Slice(e) => Type::Slice(self.runtime(e)?),
            RTy::Str => Type::Slice(self.node(Type::Integer {
                bits: 8,
                signed: false,
            })),
            RTy::FnPtr(ps, r) => {
                let mut params = vec![];
                for (m, p) in ps {
                    match (m, p) {
                        (Mode::Value, p) => {
                            if let Some(id) = self.id(p)? {
                                params.push((Mode::Value, id));
                            }
                        }
                        (m, RTy::Tuple(es)) => {
                            // Match Fx::param for indirect calls too. A unit
                            // inside a tuple is itself a component.
                            let mut pending: Vec<_> = es.iter().rev().collect();
                            while let Some(e) = pending.pop() {
                                if *m == Mode::Shared
                                    && let RTy::Tuple(children) = e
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
                        (m, p) => {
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
            RTy::Tuple(ts) => return self.aggregate(t, ts),
            RTy::Package(payload, groups) => {
                let mut parts = vec![payload.as_ref().clone()];
                for group in groups {
                    parts.push(super::body::byte_ptr());
                    parts.extend(
                        group
                            .iter()
                            .map(|i| RTy::Ptr(Box::new(RTy::Table(i.clone())))),
                    );
                }
                return self.aggregate(t, &parts);
            }
            RTy::Record(n) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.image().structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    fields: vec![],
                });
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::FnPtr(
                    vec![
                        (crate::Mode::Value, bp.clone()),
                        (crate::Mode::Value, bp.clone()),
                    ],
                    Box::new(RTy::unit()),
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
                if *n > 0 {
                    fields.push(Field {
                        name: "args".into(),
                        ty: self.runtime(&RTy::Array(Box::new(bp), *n as u64))?,
                    });
                }
                self.image().structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTy::Table(r#trait) => {
                let s = self.program.structs.len();
                let id = self.reserve(t, Type::Struct(s));
                self.image().structs.push(Struct {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    copy: true,
                    discard: true,
                    has_erased_fields: false,
                    fields: vec![],
                });
                let mut fields = vec![];
                for (i, (_, sig)) in runtime_members(self.cx, r#trait)?.into_iter().enumerate() {
                    let ty = self.runtime(&thunk_abi(self.cx, sig)?)?;
                    fields.push(Field {
                        name: i.to_string(),
                        ty,
                    });
                }
                let word = self.runtime(&self.cx.usize_rty())?;
                let bp = super::body::byte_ptr();
                let drop = self.runtime(&RTy::FnPtr(
                    vec![(crate::Mode::Value, bp.clone()), (crate::Mode::Value, bp)],
                    Box::new(RTy::unit()),
                ))?;
                for a in &trait_decl(self.cx, r#trait)?.assocs {
                    for (w, ty) in [("size", word), ("align", word), ("drop", drop)] {
                        fields.push(Field {
                            name: format!("{a}.{w}"),
                            ty,
                        });
                    }
                }
                self.image().structs[s].fields = fields;
                return Ok(Some(id));
            }
            RTy::Named { name, .. } => {
                let ty = to_ty(t);
                if let Some(decl) = declared(&self.cx.p.structs, name) {
                    let s = self.program.structs.len();
                    let id = self.reserve(t, Type::Struct(s));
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
                        fields: vec![],
                    });
                    let decl_fields = self.cx.struct_fields(&ty)?;
                    let mut fields = vec![];
                    for (f, ft) in &decl_fields {
                        let rt = self.cx.rty(ft)?;
                        if let Some(ty) = self.id(&rt)? {
                            fields.push(Field {
                                name: f.clone(),
                                ty,
                            });
                        }
                    }
                    let d = &mut self.image().structs[s];
                    d.has_erased_fields = fields.len() != decl_fields.len();
                    d.fields = fields;
                    return Ok(Some(id));
                }
                let e = self.program.enums.len();
                let id = self.reserve(t, Type::Enum(e));
                let untagged = declared(&self.cx.p.enums, name).is_some_and(|d| d.union);
                self.image().enums.push(Enum {
                    name: t.to_string(),
                    linkage: crate::Linkage::Internal,
                    variants: vec![],
                    untagged,
                });
                let mut variants = vec![];
                for (v, payload) in self.cx.enum_variants(&ty)? {
                    let mut fields = vec![];
                    for ft in &payload {
                        let rt = self.cx.rty(ft)?;
                        fields.extend(self.id(&rt)?);
                    }
                    variants.push(Variant { name: v, fields });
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

/// How deeply a type nests: 1 for a type with no type in it.
fn ty_depth(t: &Ty) -> usize {
    1 + match t {
        Ty::Ptr { target } => ty_depth(target),
        Ty::Any { body, .. } => ty_depth(body),
        Ty::Array { elem, .. } | Ty::Slice { elem } => ty_depth(elem),
        Ty::Tuple { elems, .. } => elems.iter().map(ty_depth).max().unwrap_or(0),
        Ty::Named { args, .. } | Ty::Assoc { args, .. } => {
            args.iter().map(ty_depth).max().unwrap_or(0)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => params
            .iter()
            .chain(std::iter::once(&**ret))
            .map(ty_depth)
            .max()
            .unwrap_or(0),
        _ => 0,
    }
}

/// The deepest type argument an instance may take. A generic function that
/// calls itself at ever larger types would ask for instances without end,
/// so compiling it once per argument stops here.
const INSTANCE_DEPTH: usize = 64;

/// The error of an instance whose function asks for instances at ever
/// larger types.
fn unbounded(f: &str) -> crate::Error {
    crate::Error {
        kind: crate::ErrorKind::Unsupported,
        function: None,
        message: format!(
            "{f} is called at ever larger types, so it cannot be compiled once per type"
        ),
        path: vec![],
    }
}
