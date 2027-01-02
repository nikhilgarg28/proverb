//! The program that a session assembled last. A revision replaces the rows
//! of the declarations that an edit reaches, so that everything else, and
//! each page that holds none of them, stays the very one that later stages
//! know already.
use super::super::rows::{self, Declared, Rows};
use super::super::said::{Withdrawn, model_name};
use super::super::{FnOrigins, bound_name, computes, declarations_of, described, has_cases, sizes};
use super::admission::{Admission, Logic};
use super::names::{Names, Reach, Trees};
use super::*;
use crate::entry::{self, Functions};
use proverb_core::chapter13::lookup::{self, declared};
use proverb_core::chapter13::snaps::{self, Eliminator, SnapDecl};
use proverb_core::layered::LayeredVec;
use proverb_types::Replacement;
use proverb_types::identity::Identity;
use std::collections::{BTreeSet, HashSet};

/// Where a session keeps each row of a table, by name. Later stages know a
/// row by its position, so one that stays keeps its place when others are
/// added or removed, whatever their order in the source. A new row takes the
/// first free place. The first revision is in source order, as every program
/// is without a session.
#[derive(Default)]
pub(super) struct Places {
    at: FxMap<Arc<str>, usize>,
    names: Vec<Arc<str>>,
}

/// The places in each table whose order is the session's to choose.
#[derive(Default)]
pub(super) struct Tables {
    fns: Places,
    bodies: Places,
    statics: Places,
    structs: Places,
    enums: Places,
    snaps: Places,
    traits: Places,
    impls: Places,
    origins: Places,
}

/// A table of a program: the library's rows, then one for each name.
trait Table {
    type Row: PartialEq;
    fn len(&self) -> usize;
    fn holds(&self, i: usize, row: &Self::Row) -> bool;
    fn push(&mut self, row: Self::Row);
    fn set(&mut self, i: usize, row: Self::Row);
    /// Take a row away. The last one stands in its place then.
    fn take(&mut self, i: usize);
}

macro_rules! tables {
    ($($table:ty [$given:ty] { ($this:ident, $i:ident) => $there:expr, $push:ident })+) => {$(
        impl Table for $table {
            type Row = $given;
            fn len(&self) -> usize {
                self.len()
            }
            fn holds(&self, $i: usize, row: &Self::Row) -> bool {
                let $this = self;
                c::exactly(|| $there == *row)
            }
            fn push(&mut self, row: Self::Row) {
                self.$push(row)
            }
            fn set(&mut self, i: usize, row: Self::Row) {
                self.set(i, row)
            }
            fn take(&mut self, i: usize) {
                self.swap_remove(i);
            }
        }
    )+};
}

tables! {
    c::Signatures [(String, c::FnSig)] { (table, i) => table[i], push }
    c::Bodies [c::SharedBody] { (table, i) => table.row(i), push_shared }
    LayeredVec<c::StaticDecl> [c::StaticDecl] { (table, i) => table[i], push }
    LayeredVec<c::StructDecl> [c::StructDecl] { (table, i) => table[i], push }
    LayeredVec<c::EnumDecl> [c::EnumDecl] { (table, i) => table[i], push }
    LayeredVec<SnapDecl> [SnapDecl] { (table, i) => table[i], push }
    LayeredVec<c::TraitDecl> [c::TraitDecl] { (table, i) => table[i], push }
    LayeredVec<c::Impl> [c::Impl] { (table, i) => table[i], push }
    LayeredVec<FnOrigins> [FnOrigins] { (table, i) => table[i], push }
}

/// What an edit does to one table.
struct Change<T> {
    /// the names of the rows that the declarations it reaches had
    old: Vec<String>,
    now: Vec<(String, T)>,
}

impl<T> Default for Change<T> {
    fn default() -> Self {
        Change {
            old: vec![],
            now: vec![],
        }
    }
}

impl<T: PartialEq> Change<T> {
    fn left(&mut self, rows: impl IntoIterator<Item = String>) {
        self.old.extend(rows);
    }

    fn come(&mut self, rows: impl IntoIterator<Item = T>, name: impl Fn(&T) -> &str) {
        let rows = rows.into_iter().map(|row| (name(&row).to_owned(), row));
        self.now.extend(rows);
    }

    /// Leave only what differs from the table. None if a name that comes is
    /// one that another declaration has.
    fn settle(&mut self, places: &Places, table: &impl Table<Row = T>) -> Option<()> {
        let old: HashSet<&str> = self.old.iter().map(String::as_str).collect();
        let taken = |name: &str| places.at.contains_key(name) && !old.contains(name);
        if self.now.iter().any(|(name, _)| taken(name)) {
            return None;
        }
        let now: HashSet<&str> = self.now.iter().map(|(name, _)| name.as_str()).collect();
        let stays: Vec<bool> = self.old.iter().map(|name| now.contains(&**name)).collect();
        if now.len() != self.now.len() {
            return None;
        }
        let mut stays = stays.into_iter();
        self.old.retain(|_| !stays.next().expect("one for each"));
        self.now.retain(|(name, row)| {
            let at = places.of(table, name);
            at.is_none_or(|at| !table.holds(at, row))
        });
        Some(())
    }
}

impl Places {
    /// The place of each name, in the order given.
    pub fn assign(&mut self, names: &[&str]) -> Vec<usize> {
        let mut now: Vec<Option<Arc<str>>> = vec![None; names.len()];
        let kept: Vec<_> = names
            .iter()
            .map(|&name| {
                let (name, &place) = self.at.get_key_value(name)?;
                let free = now.get_mut(place).filter(|there| there.is_none())?;
                *free = Some(name.clone());
                Some(place)
            })
            .collect();
        let mut free = 0;
        let mut places = Vec::with_capacity(names.len());
        for (place, &name) in kept.into_iter().zip(names) {
            places.push(place.unwrap_or_else(|| {
                while now[free].is_some() {
                    free += 1;
                }
                now[free] = Some(name.into());
                free
            }));
        }
        let now = now.into_iter().map(|name| name.expect("a name for each"));
        self.names = now.collect();
        self.at = self.names.iter().cloned().zip(0..).collect();
        places
    }

    /// Whether each row of `table` after the library's has a name of its own.
    fn cover(&self, table: &impl Table, library: usize) -> bool {
        self.at.len() == table.len() - library
    }

    /// The position in `table` of the row of its own with this name.
    fn of(&self, table: &impl Table, name: &str) -> Option<usize> {
        Some(table.len().checked_sub(self.names.len())? + self.at.get(name)?)
    }

    /// A table with a settled change made, its rows in any order.
    fn changed<T: Table + Clone>(&self, table: &T, change: &Change<T::Row>) -> T
    where
        T::Row: Clone,
    {
        let mut out = table.clone();
        for (name, row) in &change.now {
            match self.of(table, name) {
                Some(at) => out.set(at, row.clone()),
                None => out.push(row.clone()),
            }
        }
        let gone = change.old.iter();
        let mut gone: Vec<_> = gone.filter_map(|name| self.of(table, name)).collect();
        gone.sort_unstable();
        gone.into_iter().rev().for_each(|at| out.take(at));
        out
    }

    /// Put the rows that come into a table, each at the place of its name,
    /// and take the old ones away. No name does both.
    fn revise<T: Table>(&mut self, table: &mut T, change: Change<T::Row>) {
        let library = table.len() - self.names.len();
        let mut new = Vec::new();
        for (name, row) in change.now {
            match self.at.get(&*name) {
                Some(place) => table.set(library + place, row),
                None => new.push((name, row)),
            }
        }
        let gone = change.old.iter();
        let mut free: Vec<_> = gone.filter_map(|name| self.at.remove(&**name)).collect();
        free.sort_unstable();
        let mut free = free.into_iter();
        for (name, row) in new {
            let name: Arc<str> = name.into();
            let place = match free.next() {
                Some(place) => {
                    table.set(library + place, row);
                    self.names[place] = name.clone();
                    place
                }
                None => {
                    table.push(row);
                    self.names.push(name.clone());
                    self.names.len() - 1
                }
            };
            self.at.insert(name, place);
        }
        for place in free.rev() {
            table.take(library + place);
            self.names.swap_remove(place);
            if let Some(moved) = self.names.get(place) {
                *self.at.get_mut(moved).expect("a name that stands") = place;
            }
        }
    }
}

/// How many declarations give each row that several can give alike.
#[derive(Default)]
struct Givers(FxMap<String, u32>);

impl Givers {
    fn count<'a>(&mut self, names: impl Iterator<Item = &'a String>) {
        for name in names {
            match self.0.get_mut(name) {
                Some(givers) => *givers += 1,
                None => {
                    self.0.insert(name.clone(), 1);
                }
            }
        }
    }

    /// Bring the numbers in line with an edit, and have `change` say which
    /// rows the program gains and loses by it. The library's stand in its
    /// own. `row` makes the row of what is given under a name.
    fn revise<Given, Row>(
        &mut self,
        by: Shared<Given>,
        library: impl Fn(&str) -> bool,
        row: impl Fn(&str, Given) -> Row,
        change: &mut Change<Row>,
    ) {
        for (name, (by, given)) in by.0 {
            let givers = self.0.entry(name.clone()).or_default();
            let now = u32::try_from(i64::from(*givers) + by).expect("givers counted before");
            let before = std::mem::replace(givers, now);
            match (before, now) {
                (0, 1..) if !library(&name) => {
                    let given = given.expect("what a new declaration gives");
                    let row = row(&name, given);
                    change.now.push((name, row));
                }
                (1.., 0) if !library(&name) => change.old.push(name),
                _ => {}
            }
        }
    }
}

/// By how much an edit makes the number of declarations that give a row
/// grow, and the row where one that comes gives it.
struct Shared<Row>(BTreeMap<String, (i64, Option<Row>)>);

impl<Row> Default for Shared<Row> {
    fn default() -> Self {
        Shared(BTreeMap::new())
    }
}

impl<Row> Shared<Row> {
    fn left(&mut self, names: impl IntoIterator<Item = String>) {
        for name in names {
            self.0.entry(name).or_default().0 -= 1;
        }
    }

    fn come(&mut self, rows: impl IntoIterator<Item = (String, Row)>) {
        for (name, row) in rows {
            let (by, known) = self.0.entry(name).or_default();
            *by += 1;
            *known = Some(row);
        }
    }
}

/// Unfilled assembly only. Admission is allowed to modify its own copy.
/// The typed parent and the store lineage are independent requirements.
pub(super) struct Assembly {
    library: c::Program,
    program: c::Program,
    origins: LayeredVec<FnOrigins>,
    /// by the functions that call each primitive operation
    prims: Givers,
    /// by the declarations with a handle to each constant
    placed: Givers,
    /// The name of the host's entry in place of each function that has one.
    entries: FxMap<String, String>,
    /// what the declarations say of each other, once an edit needs it
    names: Option<Names>,
    /// the order of the definitions and inductive types, once an edit
    /// changes one
    admission: Option<Admission>,
}

/// How a revision's declarations differ from those of the program assembled
/// last.
struct Edits<'a> {
    gone: HashSet<Identity>,
    changed: FxMap<Identity, &'a Replacement>,
    /// those that were exported again and are no other ones
    same: Vec<&'a Replacement>,
    /// those of which more than a function's body is another one
    declared: Vec<Identity>,
}

impl<'a> Edits<'a> {
    fn trees<'b>(&'b self, items: &'b FxMap<Identity, Box<Entry>>) -> Trees<'b> {
        Trees::new(items, &self.changed, &self.gone)
    }
}

/// A declaration of this revision, elaborated.
struct Lowered {
    key: Identity,
    tree: Arc<t::TypedDecl>,
    item: Elaborated,
    dependencies: Dependencies,
}

/// What an edit does to a program.
#[derive(Default)]
struct Changes {
    fns: Change<(String, c::FnSig)>,
    bodies: Change<c::SharedBody>,
    statics: Change<c::StaticDecl>,
    structs: Change<c::StructDecl>,
    enums: Change<c::EnumDecl>,
    snaps: Change<SnapDecl>,
    traits: Change<c::TraitDecl>,
    impls: Change<c::Impl>,
    origins: Change<FnOrigins>,
    /// the names of the old definitions and inductive types
    logic: Vec<String>,
    now: Logic,
    /// the primitives that functions call
    prims: Shared<Arc<c::FnSig>>,
    /// the constants that handles lead to
    placed: Shared<c::StaticDecl>,
    /// what the trait members that come give their traits
    members: FxMap<String, Declared>,
    /// how many declarations are elaborated for it
    lowered: usize,
}

impl Changes {
    fn leave(&mut self, rows: Rows) {
        self.fns.left(rows.fns.into_iter().map(|(name, _)| name));
        let bodies = rows.bodies.iter();
        self.bodies.left(bodies.map(|body| body.name().to_owned()));
        self.statics.left(rows.statics.into_iter().map(|s| s.name));
        self.structs.left(rows.structs.into_iter().map(|s| s.name));
        self.enums.left(rows.enums.into_iter().map(|e| e.name));
        self.traits.left(rows.r#trait.map(|row| row.name));
        self.impls.left(rows.r#impl.map(|(name, _)| name));
        self.origins.left(rows.origins.into_iter().map(|o| o.name));
        self.logic
            .extend(rows.definitions.into_iter().map(|d| d.name));
        self.logic.extend(rows.restated.map(|adapter| adapter.name));
        self.logic
            .extend(rows.inductives.into_iter().map(|i| i.name));
        self.prims.left(rows.prims.into_keys());
        self.placed.left(rows.placed.into_keys());
    }

    fn come(&mut self, rows: Rows) {
        self.fns.come(rows.fns, |(name, _)| name);
        self.bodies.come(rows.bodies, c::SharedBody::name);
        self.statics.come(rows.statics, |s| &s.name);
        self.structs.come(rows.structs, |s| &s.name);
        self.enums.come(rows.enums, |e| &e.name);
        self.traits.come(rows.r#trait, |row| &row.name);
        self.impls.now.extend(rows.r#impl);
        self.origins.come(rows.origins, |o| &o.name);
        self.now.definitions.extend(rows.definitions);
        self.now.inductives.extend(rows.inductives);
        self.prims.come(rows.prims);
        self.placed.come(rows.placed);
    }

    /// Leave only what differs from the program. None if a name that comes
    /// is not free.
    fn settle(&mut self, places: &Tables, assembly: &Assembly) -> Option<()> {
        let p = &assembly.program;
        self.fns.settle(&places.fns, &p.fns)?;
        self.bodies.settle(&places.bodies, &p.bodies)?;
        self.statics.settle(&places.statics, &p.statics)?;
        self.structs.settle(&places.structs, &p.structs)?;
        self.enums.settle(&places.enums, &p.enums)?;
        self.traits.settle(&places.traits, &p.traits)?;
        self.impls.settle(&places.impls, &p.impls)?;
        self.origins.settle(&places.origins, &assembly.origins)
    }
}

impl ElaborationCache {
    /// Learn now what the declarations say of each other. The first edit
    /// that changes one would do it otherwise.
    pub fn prepare(&mut self) {
        if let Some(last) = &mut self.previous
            && let Some(assembly) = &mut last.assembly
        {
            assembly.names.get_or_insert_with(|| Names::of(&last.items));
            let of = || Admission::of(&assembly.library, &assembly.program);
            assembly.admission.get_or_insert_with(of);
        }
    }

    /// Order a program's own rows as this session keeps them, and what is
    /// known of each function in the same way.
    pub fn place(
        &mut self,
        library: &c::Program,
        program: &mut c::Program,
        origins: &mut [FnOrigins],
    ) {
        self.place_named(library, program, origins);
        let Some(old) = &self.previous else {
            return;
        };
        // An implementation has the name of its declaration.
        let impls = old.items.values();
        let mut impls: Vec<_> = impls
            .filter(|entry| matches!(entry.output, Elaborated::Impl(_)))
            .collect();
        impls.sort_unstable_by_key(|entry| entry.position);
        let names: Vec<_> = impls.iter().map(|entry| path(&entry.input)).collect();
        let own = program.impls.suffix_mut();
        if names.len() == own.len() {
            proverb_core::layered::place(own, self.tables.impls.assign(&names));
        }
    }

    /// Order the rows that have names of their own.
    fn place_named(
        &mut self,
        library: &c::Program,
        program: &mut c::Program,
        origins: &mut [FnOrigins],
    ) {
        use proverb_core::layered::place;
        let names: Vec<_> = program.bodies.names().skip(library.bodies.len()).collect();
        let places = self.tables.bodies.assign(&names);
        program.bodies.place_clients(places);
        macro_rules! place {
            ($($table:ident: $rows:expr, $name:expr;)+) => {$({
                let own = $rows;
                let names: Vec<_> = own.iter().map($name).collect();
                let places = self.tables.$table.assign(&names);
                place(own, places);
            })+};
        }
        place! {
            fns: program.fns.clients_mut(), |row| row.0.as_str();
            statics: program.statics.suffix_mut(), |row| row.name.as_str();
            structs: program.structs.suffix_mut(), |row| row.name.as_str();
            enums: program.enums.suffix_mut(), |row| row.name.as_str();
            snaps: program.snaps.suffix_mut(), |row| row.name.as_str();
            traits: program.traits.suffix_mut(), |row| row.name.as_str();
            origins: origins, |row| row.name.as_str();
        }
    }

    /// The position of one of the functions that `program` has after the
    /// library's, if it is the program that this session elaborated last.
    pub fn position(&self, program: &c::Program, name: &str) -> Option<usize> {
        let at = self.tables.fns.of(&program.fns, name)?;
        (at < program.fns.len() && program.fns.name(at) == name).then_some(at)
    }

    /// Keep an assembled program, so that the next revision can replace
    /// rows of it.
    pub(crate) fn retain_assembly(
        &mut self,
        version: proverb_types::ExportVersion,
        library: &c::Program,
        program: &mut c::Program,
        origins: &mut LayeredVec<FnOrigins>,
        entries: FxMap<String, String>,
    ) {
        let Some(old) = &mut self.previous else {
            return;
        };
        // Without a header per export, no edit can tell what it leaves alone.
        if !old.headed {
            return;
        }
        old.version = Some(version);
        // A name given twice is an error for a later stage to report.
        if !self.tables.cover(library, program, origins) {
            return;
        }
        let (mut prims, mut placed) = (Givers::default(), Givers::default());
        for entry in old.items.values() {
            let constants = match &entry.output {
                Elaborated::Fn(f) => {
                    // A function made for a pointer with proofs follows the
                    // signature of the one it calls, which an edit of rows
                    // would leave behind. Such a program is assembled whole
                    // each time.
                    if !f.pointers.is_empty() {
                        return;
                    }
                    prims.count(f.prims.keys());
                    &f.placed
                }
                Elaborated::Static(_, constants) => constants,
                _ => continue,
            };
            placed.count(constants.iter().map(|d| &d.name));
        }
        program.share_clients();
        origins.share_clients();
        old.assembly = Some(Assembly {
            library: library.clone(),
            program: program.clone(),
            origins: origins.clone(),
            prims,
            placed,
            entries,
            names: None,
            admission: None,
        });
    }

    /// The program of this revision, by an edit of the last one. None
    /// leaves the revision to the ordinary reducer. An error is the
    /// reducer's first one, since every declaration before it elaborates as
    /// before.
    pub(crate) fn replace(
        &mut self,
        st: &mut Store,
        base: &Env,
        library: &c::Program,
        checked: &proverb_types::Checked,
        threads: usize,
        host: &mut entry::Host<'_>,
    ) -> Option<R<(c::Program, LayeredVec<FnOrigins>)>> {
        let old = self.previous.as_mut()?;
        let assembly = old.assembly.as_ref()?;
        let edits = checked.edits_since(old.version.as_ref()?)?;
        if !old.same_store(st) || old.base.as_deref() != Some(base) || &assembly.library != library
        {
            return None;
        }
        let edits = old.edits(base, edits)?;
        let mut changes = Changes::default();
        let reach = old.reach(&edits, &mut changes)?;
        let before = old.say(st, &edits, &reach, threads);
        let result = old.lower(st, &edits, &reach, &before, &mut changes, threads);
        let result = match result {
            Some(Ok(lowered)) => changes
                .settle(&self.tables, old.assembly.as_ref()?)
                .and_then(|()| old.snapshots(st, &reach, &before, &self.tables, &mut changes))
                .and_then(|()| old.admit(&mut changes))
                .map(|()| Ok(lowered)),
            failed => failed,
        };
        if result.is_some() {
            self.streamed = 0;
            self.early = 0;
            self.environment_reused = reach.names.is_empty();
            self.sparse = true;
            let new = edits.changed.keys();
            let new = new.filter(|&key| !old.items.contains_key(key)).count();
            let all = old.items.len() - edits.gone.len() + new;
            self.counts = (all - changes.lowered, changes.lowered);
        }
        let lowered = match result {
            Some(Ok(lowered)) => lowered,
            // Nothing of a failed revision becomes a parent of the next.
            failed => {
                let env = Arc::make_mut(&mut old.env);
                env.withdraw(&reach.names);
                env.restore(before);
                return failed.map(|e| e.map(|_| unreachable!("a revision that failed")));
            }
        };
        let complete = old
            .assembly
            .as_mut()?
            .write(&mut self.tables, changes, host);
        old.version = Some(checked.export_version());
        // Core fills its own copy. Point updates detach only the relevant pages.
        let assembly = old.assembly.as_ref()?;
        let output = (assembly.program.clone(), assembly.origins.clone());

        old.keep(&edits, lowered);
        if !complete {
            old.assembly = None;
        }
        old.tag = Arc::new(());
        old.lineage = st.lineage();
        Some(Ok(output))
    }

    /// Compare what `replace` left with a whole elaboration of the same
    /// revision. A session chose the order of the rows, never what each is.
    pub(crate) fn assert_revision(
        &mut self,
        env: &Env,
        library: &c::Program,
        mut program: c::Program,
        mut origins: Vec<FnOrigins>,
        edited: &(c::Program, LayeredVec<FnOrigins>),
    ) {
        let old = self.previous.as_ref().expect("a revision was replaced");
        assert!(old.env.agrees(env), "an edit left another environment");
        if old.assembly.is_none() {
            // The host refused an entry, so the caller rejects the program.
            return;
        }
        let (edited, edited_origins) = edited;
        self.place_named(library, &mut program, &mut origins);
        fn same_rows<T: Clone + PartialEq + std::fmt::Debug>(
            whole: impl Iterator<Item = T>,
            edited: impl Iterator<Item = T>,
            key: impl Fn(&T) -> String,
        ) {
            let by_key = |rows: Vec<T>| -> BTreeMap<String, T> {
                let len = rows.len();
                let rows: BTreeMap<_, _> = rows.into_iter().map(|row| (key(&row), row)).collect();
                assert_eq!(rows.len(), len, "each row has a key of its own");
                rows
            };
            let (whole, edited) = (by_key(whole.collect()), by_key(edited.collect()));
            for (key, row) in &whole {
                assert_eq!(edited.get(key), Some(row), "an edit left another {key}");
            }
            for key in edited.keys() {
                assert!(whole.contains_key(key), "an edit left {key}");
            }
        }
        same_rows(
            program.impls.iter().cloned(),
            edited.impls.iter().cloned(),
            |row| format!("{row:?}"),
        );
        same_rows(
            program.definitions.iter().cloned(),
            edited.definitions.iter().cloned(),
            |row| row.name.clone(),
        );
        let free = |row: &proverb_core::proof_kernel::Inductive| {
            let mut row = row.clone();
            row.after = None;
            row
        };
        same_rows(
            program.inductives.iter().map(free),
            edited.inductives.iter().map(free),
            |row| row.name.clone(),
        );
        program.impls = edited.impls.clone();
        program.definitions = edited.definitions.clone();
        program.inductives = edited.inductives.clone();
        if c::exactly(|| program != *edited) {
            let rows = c::exactly(|| difference(&program, edited));
            panic!("an edit left another program: {rows}");
        }
        assert!(
            origins.iter().eq(edited_origins.iter()),
            "an edit left other origins"
        );
    }
}

/// The first row of each table at which two programs differ.
fn difference(whole: &c::Program, edited: &c::Program) -> String {
    let mut out = String::new();
    macro_rules! tables {
        ($($table:ident),*) => {$(
            let mut rows = whole.$table.iter().zip(edited.$table.iter());
            if let Some((a, b)) = rows.find(|(a, b)| a != b) {
                out += &format!("\n{}: {a:?}\nnot {b:?}", stringify!($table));
            }
            if whole.$table.len() != edited.$table.len() {
                out += &format!(
                    "\n{}: {} rows, not {}",
                    stringify!($table),
                    whole.$table.len(),
                    edited.$table.len()
                );
            }
        )*};
    }
    tables!(
        structs, enums, snaps, traits, impls, fns, erased_fns, bodies, statics, bound, reserved,
        open
    );
    out
}

impl Tables {
    /// Whether each row after the library's has a name of its own.
    fn cover(
        &self,
        library: &c::Program,
        program: &c::Program,
        origins: &LayeredVec<FnOrigins>,
    ) -> bool {
        self.fns.cover(&program.fns, library.fns.len())
            && self.bodies.cover(&program.bodies, library.bodies.len())
            && (self.statics).cover(&program.statics, library.statics.len())
            && (self.structs).cover(&program.structs, library.structs.len())
            && self.enums.cover(&program.enums, library.enums.len())
            && self.snaps.cover(&program.snaps, library.snaps.len())
            && self.traits.cover(&program.traits, library.traits.len())
            && self.impls.cover(&program.impls, library.impls.len())
            && self.origins.cover(origins, 0)
    }
}

impl Assembly {
    /// Bring the program in line with an edit. False if the host refuses an
    /// entry, so that the caller will reject the program.
    fn write(&mut self, tables: &mut Tables, changes: Changes, host: &mut entry::Host<'_>) -> bool {
        let program = &mut self.program;
        let mut fns = changes.fns;
        // Only a function that is declared otherwise can have another entry.
        let mut callable: Vec<String> = fns.old.clone();
        callable.extend(fns.now.iter().map(|(name, _)| name.clone()));
        let come: Vec<String> = fns.now.iter().map(|(name, _)| name.clone()).collect();
        let library = &self.library;
        let known = |name: &str| library.fns.named(name).is_some();
        let row = |name: &str, sig| (name.to_owned(), Arc::unwrap_or_clone(sig));
        self.prims.revise(changes.prims, known, row, &mut fns);
        let mut statics = changes.statics;
        let known = |name: &str| library.statics.iter().any(|d| d.name == name);
        let row = |_: &str, constant| constant;
        self.placed.revise(changes.placed, known, row, &mut statics);
        tables.fns.revise(&mut program.fns, fns);
        tables.bodies.revise(&mut program.bodies, changes.bodies);
        tables.statics.revise(&mut program.statics, statics);
        tables.structs.revise(&mut program.structs, changes.structs);
        tables.enums.revise(&mut program.enums, changes.enums);
        tables.snaps.revise(&mut program.snaps, changes.snaps);
        tables.traits.revise(&mut program.traits, changes.traits);
        tables.impls.revise(&mut program.impls, changes.impls);
        tables.origins.revise(&mut self.origins, changes.origins);
        if callable.is_empty() {
            return true;
        }

        let mut old: Vec<_> = (callable.iter())
            .filter_map(|function| self.entries.remove(function))
            .collect();
        let at = |name: &str| tables.fns.of(&program.fns, name);
        let functions = Functions::kept(program, &at);
        let now = entry::entries(&functions, come.iter().map(String::as_str), host);
        let complete = now.is_ok();
        let mut sigs = Change::default();
        let mut bodies = Change::default();
        for (function, (name, sig, body)) in now.unwrap_or_default() {
            old.retain(|old| *old != name);
            self.entries.insert(function, name.clone());
            sigs.now.push((name.clone(), (name.clone(), sig)));
            bodies
                .now
                .push((name.clone(), c::SharedBody::new(name, &body)));
        }
        (sigs.old, bodies.old) = (old.clone(), old);
        tables.fns.revise(&mut program.fns, sigs);
        tables.bodies.revise(&mut program.bodies, bodies);
        complete
    }
}

/// Whether a session follows edits of this declaration. What a language item
/// says, every part of a program can depend on.
fn followed(base: &Env, d: &t::TypedDecl) -> bool {
    let item = match &d.kind {
        t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => f.attrs.lang.is_some(),
        _ => false,
    };
    let bound = |(path, lang): &(t::PathId, String)| {
        bound_name(lang).is_none_or(|core| base.bound.get(d.path_of(*path)) == Some(&core))
    };
    !item && d.lang.is_none() && d.langs.iter().all(bound)
}

impl Snapshot {
    /// The declarations that differ, when a session can follow them all.
    fn edits<'a>(&self, base: &Env, edits: proverb_types::Edits<'a>) -> Option<Edits<'a>> {
        // One that came since that revision was never in the program.
        let gone = edits.gone.into_iter();
        let gone: HashSet<_> = gone.filter(|key| self.items.contains_key(key)).collect();
        let entry = |c: &proverb_types::Replacement| self.items.get(&c.key);
        // A body can be checked again and be the same, when it reads the
        // type of something that is another one otherwise.
        let (same, changed): (Vec<_>, Vec<_>) = edits.changed.into_iter().partition(|&c| {
            entry(c).is_some_and(|entry| entry.header.end == c.end && entry.matches(&c.tree))
        });
        let mut declared = Vec::new();
        for change in &changed {
            let same = entry(change).is_some_and(|entry| {
                entry.header.end == change.end
                    && same_runtime_header(&entry.input, &change.tree, change.end)
            });
            if !same {
                declared.push(change.key);
            }
        }
        let trees = declared.iter().chain(&gone);
        let old = trees.filter_map(|key| Some(&*self.items.get(key)?.input));
        let new = changed.iter().map(|change| &*change.tree);
        if !old.chain(new).all(|d| followed(base, d)) {
            return None;
        }
        // The sparse tables have no rows for Program.open. Reassemble when
        // a definition enters or leaves it, including a rename. A body edit
        // that preserves the public path can still use the sparse tables.
        let opened =
            |d: &t::TypedDecl| super::super::is_open(d).then(|| d.path_of(d.path).to_owned());
        let prior = |key| self.items.get(key).and_then(|entry| opened(&entry.input));
        if changed.iter().any(|c| prior(&c.key) != opened(&c.tree))
            || gone.iter().any(|key| prior(key).is_some())
        {
            return None;
        }
        // Only a whole assembly defines the measures that a program names.
        let measured = |d: &t::TypedDecl| -> BTreeSet<String> {
            let paths = d.sized.iter();
            paths.map(|path| d.path_of(*path).to_owned()).collect()
        };
        let before = |key| self.items.get(key).map(|entry| measured(&entry.input));
        if changed
            .iter()
            .any(|c| before(&c.key).unwrap_or_default() != measured(&c.tree))
            || gone
                .iter()
                .any(|key| before(key).is_some_and(|names| !names.is_empty()))
        {
            return None;
        }
        Some(Edits {
            gone,
            changed: changed.into_iter().map(|c| (c.key, c)).collect(),
            same,
            declared,
        })
    }

    /// What the edits reach through the headers of declarations, and which
    /// rows go with those. None if the search has a part in one of them.
    fn reach(&mut self, edits: &Edits, changes: &mut Changes) -> Option<Reach> {
        let assembly = self.assembly.as_mut()?;
        assembly.names.take_if(|names| names.outgrown());
        let quiet = edits.declared.is_empty() && edits.gone.is_empty();
        if !quiet {
            let names = || Names::of(&self.items);
            assembly.names.get_or_insert_with(names);
        }
        if let Some(names) = &mut assembly.names {
            names.learn(&self.items, edits.changed.values().copied());
        }
        let mut reach = Reach::default();
        if let Some(names) = assembly.names.as_ref().filter(|_| !quiet) {
            let trees = edits.trees(&self.items);
            let old = edits.declared.iter().chain(&edits.gone);
            let old: Vec<_> = old.filter_map(|key| trees.before(key)).collect();
            let new = edits.declared.iter();
            let new = new.filter_map(|key| Some((*key, trees.get(key)?)));
            reach = names.reach(&self.env, &trees, &old, &new.collect::<Vec<_>>());
        }
        let again: HashSet<&Identity> = reach.again.iter().collect();
        for key in again.iter().copied().chain(&edits.gone) {
            if let Some(entry) = self.items.get(key) {
                let rows = entry.rows(&self.env, *key);
                rows.unfilled.is_empty().then_some(())?;
                (rows.bound.is_empty()).then_some(())?;
                changes.leave(rows);
            }
        }
        Some(reach)
    }

    /// Have the environment say what the declarations that the edits reach
    /// say now. All of them come before any body, which can read any of
    /// them. Gives what it said before.
    fn say(&mut self, st: &mut Store, edits: &Edits, reach: &Reach, threads: usize) -> Withdrawn {
        let env = Arc::make_mut(&mut self.env);
        let before = env.withdraw(&reach.names);
        if reach.again.is_empty() {
            return before;
        }
        let trees = edits.trees(&self.items);
        let again = reach.again.iter().filter_map(|key| trees.get(key));
        let mut decls: Vec<_> = again.map(|tree| tree.decl.clone()).collect();
        decls.sort_unstable_by_key(|d| (d.file, d.node.0));
        let width = env.pointer_width;
        let mut now = std::mem::replace(env, Env::empty(width)).source(&decls);
        for name in &reach.names {
            if let Some(opened) = now.source_logic.get_mut(&**name) {
                *opened = reach.opens(name);
            }
        }
        *env = now.with_inputs(st, &decls, threads);
        // Declarations are elaborated over the terms of their environment.
        let terms = decls.iter().any(|d| match &d.kind {
            t::DeclKind::Fn(f) => described(d, f),
            kind => matches!(
                kind,
                t::DeclKind::Struct(_)
                    | t::DeclKind::Enum(_)
                    | t::DeclKind::Trait(_)
                    | t::DeclKind::Static { .. }
            ),
        });
        if terms {
            let sealed = std::mem::take(st).seal();
            *st = Store::over_sealed(sealed.clone());
            self.terms = Some(sealed);
        }
        before
    }

    /// Elaborate what the edits reach, and find the rows that go and come
    /// with it. None when the search has a part in one of them.
    fn lower(
        &self,
        st: &mut Store,
        edits: &Edits,
        reach: &Reach,
        before: &Withdrawn,
        changes: &mut Changes,
        threads: usize,
    ) -> Option<R<Vec<Lowered>>> {
        let assembly = self.assembly.as_ref()?;
        let trees = edits.trees(&self.items);
        let again: HashSet<&Identity> = reach.again.iter().collect();
        // Those that only their bodies lead to.
        let mut bodies: Vec<Identity> = (edits.changed.keys())
            .filter(|key| !again.contains(key))
            .copied()
            .collect();
        if let Some(names) = &assembly.names {
            let same = |i: usize| {
                let (name, said) = &before.said[i];
                self.env.still_says(name, said)
            };
            bodies.extend(names.bodies(&trees, reach, same));
        }
        bodies.sort_unstable();
        bodies.dedup();
        let mut signatures = FxMap::default();
        for key in &bodies {
            let Some(entry) = self.items.get(key) else {
                continue;
            };
            let mut rows = entry.rows(&self.env, *key);
            if !rows.bound.is_empty()
                || !rows.unfilled.definitions.is_empty()
                || rows.unfilled.decider.is_some()
                || rows.unfilled.proposition.is_some()
            {
                return None;
            }
            // Nothing that its signature says is another thing now, and the
            // proofs that the search found for it are in the program.
            let fns = std::mem::take(&mut rows.fns);
            let holes = std::mem::take(&mut rows.unfilled.signature);
            signatures.insert(*key, (fns, holes, rows.member.take()));
            changes.leave(rows);
        }

        let mut keys: Vec<_> = reach.again.iter().chain(&bodies).copied().collect();
        keys.sort_unstable_by_key(|key| trees.get(key).map(|tree| tree.site()));
        let decls: Option<Vec<_>> = keys.iter().map(|key| Some(trees.get(key)?.decl)).collect();
        let decls = decls?;
        changes.lowered = decls.len();
        let terms = self.terms.as_ref()?;
        // A thread costs more than a few small functions.
        let threads = if keys.len() < 8 { 1 } else { threads };
        let products = proverb_resolve::in_parallel(keys.len(), threads, |i| {
            lower(terms, &self.env, decls[i], None, true)
        });
        let mut all = Vec::with_capacity(keys.len());
        let mut traits = Vec::new();
        let mut computes = computes::Computes::new(&self.env);
        for ((key, tree), product) in keys.into_iter().zip(decls).zip(products) {
            let (own, mut item, dependencies) = match product {
                Ok(product) => product,
                Err(e) => return Some(Err(e)),
            };
            item.ids(&mut c::ids::Moved::new(&own, st));
            let mut rows = match Rows::of(&self.env, tree, Some(key), item.clone()) {
                Ok(rows) => rows,
                Err(e) => return Some(Err(e.in_declaration(tree))),
            };
            if let Some(adapter) = rows.restated.take() {
                match adapter.lowered(st, &self.env, tree.node) {
                    Ok(definition) => rows.definitions.push(definition),
                    Err(e) => return Some(Err(e.in_declaration(tree))),
                }
            }
            if let Some((fns, holes, member)) = signatures.remove(&key) {
                let now = (&rows.fns, &rows.unfilled.signature, &rows.member);
                if c::exactly(|| (&fns, &holes, &member) != now) {
                    return None;
                }
                rows.fns.clear();
                rows.unfilled.signature.clear();
            }
            if !rows.unfilled.is_empty() || !rows.bound.is_empty() || !rows.pointers.is_empty() {
                return None;
            }
            // A decider can call it, and may not come to use `classical!`:
            // a new way there leads through a declaration that changed.
            if let Some(def) = self.env.logic_fns.get(path(tree))
                && computes::returns_value(def)
                && computes.classical(&def.value).is_some()
            {
                return None;
            }
            if let Some(member) = rows.member.take() {
                changes.members.insert(path(tree).to_owned(), member);
            }
            traits.extend(rows.r#trait.take().map(|row| (row, tree)));
            changes.come(rows);
            all.push(Lowered {
                key,
                tree: tree.clone(),
                item,
                dependencies,
            });
        }
        for (mut row, tree) in traits {
            rows::join(&mut row, tree, |member| changes.members.remove(member));
            changes.traits.now.push((row.name.clone(), row));
        }
        // The models of run-time structs and enums.
        let models = before.models().map(|i| i.name.clone());
        changes.logic.extend(models);
        for name in &reach.names {
            let model = declared(&self.env.model_inductives, &model_name(name));
            changes.now.inductives.extend(model.cloned());
        }
        Some(Ok(all))
    }

    /// The snapshot types of the structs, enums and unions that the edits
    /// reach, with what the kernel declares for each. None if one that
    /// mentions itself or one of its group is another one: its case analysis
    /// is written from the type of its recursor, which a kernel gives that has
    /// admitted it.
    fn snapshots(
        &self,
        st: &mut Store,
        reach: &Reach,
        before: &Withdrawn,
        tables: &Tables,
        changes: &mut Changes,
    ) -> Option<()> {
        let now = reach.names.iter();
        let now: Vec<_> = now
            .filter_map(|name| declared(&self.env.snaps, name))
            .collect();
        if now.is_empty() && before.snaps().next().is_none() {
            return Some(());
        }
        let program = &self.assembly.as_ref()?.program;
        let mut linked = declarations_of(program);
        linked.structs = tables.structs.changed(&program.structs, &changes.structs);
        linked.enums = tables.enums.changed(&program.enums, &changes.enums);
        linked.traits = tables.traits.changed(&program.traits, &changes.traits);
        linked.impls = tables.impls.changed(&program.impls, &changes.impls);
        for i in &changes.now.inductives {
            match lookup::position(&linked.inductives, &i.name) {
                Some(at) => linked.inductives.set(at, i.clone()),
                None => linked.inductives.push(i.clone()),
            }
        }
        // Each is over the parameters that elaboration read it with. Their
        // types are the declaration's.
        let stays = |name: &str| now.iter().any(|d| d.name == name);
        let gone = before.snaps().filter(|d| !stays(&d.name));
        let known = Change {
            old: gone.map(|d| d.name.clone()).collect(),
            now: now.iter().map(|d| (d.name.clone(), (*d).clone())).collect(),
        };
        linked.snaps = tables.snaps.changed(&program.snaps, &known);
        let declare = |linked: &mut c::Program, d: &SnapDecl| {
            let at = lookup::position(&linked.snaps, &d.name).expect("a type declared above");
            linked.snaps.set(at, d.clone());
        };
        let mut found = Vec::with_capacity(now.len());
        for read in now {
            let mut d = snaps::template(st, &linked, &read.name)?;
            let params = |d: &SnapDecl| d.params.iter().map(|(x, _)| x.clone()).collect::<Vec<_>>();
            if params(&d) != params(read) {
                return None;
            }
            d.recursive = read.recursive;
            d.group.clone_from(&read.group);
            declare(&mut linked, &d);
            found.push(d);
        }
        let mut same = HashSet::new();
        for mut d in found {
            let made = d.inductive(st, linked.types(), None).ok()?;
            d.recursive = snaps::mentions_group(&made.inductive);
            declare(&mut linked, &d);
            let now = &made.inductive;
            let old = declared(&program.inductives, &now.name);
            // Field getters use the result sort of nested snapshots. The
            // linked declarations still have the previous sorts, so rebuild
            // together if a snapshot changed its level binders or type.
            if old
                .is_some_and(|old| old.level_params != now.level_params || old.r#type != now.r#type)
            {
                return None;
            }
            let kept = old.is_some_and(|old| {
                (old.params, &old.ctors, &old.group) == (now.params, &now.ctors, &now.group)
            });
            if kept && declared(&program.snaps, &d.name) == Some(&d) {
                same.insert(d.name);
                continue;
            }
            if d.recursive {
                return None;
            }
            changes.now.definitions.extend(d.get_defs(st, &made));
            changes.now.inductives.push(made.inductive);
            changes.snaps.now.push((d.name.clone(), d));
        }
        for old in before.snaps().filter(|d| !same.contains(&d.name)) {
            let old = declared(&program.snaps, &old.name)?;
            changes.logic.push(old.type_name());
            changes.logic.extend(old.definition_names(st));
            changes.snaps.old.push(old.name.clone());
        }
        changes.snaps.settle(&tables.snaps, &program.snaps)
    }

    /// Put the definitions and inductive types that come into the program,
    /// each after what it uses. None if one needs itself.
    fn admit(&mut self, changes: &mut Changes) -> Option<()> {
        let old = std::mem::take(&mut changes.logic);
        let now = std::mem::take(&mut changes.now);
        if old.is_empty() && now.definitions.is_empty() && now.inductives.is_empty() {
            return Some(());
        }
        let assembly = self.assembly.as_mut()?;
        assembly.admission.take_if(|admission| admission.outgrown());
        let (library, program) = (&assembly.library, &mut assembly.program);
        let of = || Admission::of(library, program);
        let mut admission = assembly.admission.take().unwrap_or_else(of);
        // What only a whole assembly writes for a type: its measure, and its
        // case analysis when its recursor has more motives.
        let written = |ty: &String| {
            let defined = |name: &String| admission.has(name) && !old.contains(name);
            defined(&sizes::by_name(ty)) || defined(&Eliminator::Cases.name(ty, true))
        };
        if old.iter().any(written) || now.inductives.iter().any(has_cases) {
            return None;
        }
        let names =
            (now.definitions.iter().map(|d| &d.name)).chain(now.inductives.iter().map(|i| &i.name));
        let mut come = HashSet::new();
        for name in names {
            if !come.insert(name.as_str()) || admission.has(name) && !old.contains(name) {
                return None;
            }
        }
        let gone = old.iter().filter(|name| !come.contains(name.as_str()));
        let gone: Vec<_> = gone.cloned().collect();
        admission.revise(library, program, &gone, now).ok()?;
        assembly.admission = Some(admission);
        Some(())
    }

    /// Go on from this revision.
    fn keep(&mut self, edits: &Edits, lowered: Vec<Lowered>) {
        let mut names = self.assembly.as_mut().and_then(|a| a.names.as_mut());
        let input = |entry: &Entry| entry.input.clone();
        for key in edits.gone.iter().chain(&edits.declared) {
            if let Some(names) = &mut names {
                let old = self.items.get(key).map(|entry| input(entry));
                let new = edits.changed.get(key).map(|change| &*change.tree);
                names.commit(old.as_deref(), new);
            }
        }
        for key in &edits.gone {
            self.items.remove(key);
        }
        for change in &edits.same {
            let entry = self.items.get_mut(&change.key);
            entry.expect("an entry is the same").header = Header::of(change);
        }
        for new in lowered {
            let header = match edits.changed.get(&new.key) {
                Some(change) => Header::of(change),
                None => self.items[&new.key].header.clone(),
            };
            let entry = Entry {
                // It stands after everything else, in any order.
                position: usize::MAX,
                header,
                input: new.tree,
                output: new.item,
                dependencies: new.dependencies,
            };
            self.items.insert(new.key, Box::new(entry));
        }
    }
}

impl Entry {
    /// What the declaration gave its program, by the environment that it
    /// was elaborated in.
    fn rows(&self, env: &Env, key: Identity) -> Rows {
        Rows::of(env, &self.input, Some(key), self.output.clone())
            .unwrap_or_else(|_| unreachable!("the program has these rows"))
    }
}

fn path(d: &t::TypedDecl) -> &str {
    d.path_of(d.path)
}

#[cfg(test)]
mod tests {
    use super::super::super::text_place;
    use super::*;

    #[test]
    fn functions_keep_their_place_in_a_session() {
        let mut places = Places::default();
        for (names, expected) in [
            // the first revision is in source order
            ("a b c d", vec![0, 1, 2, 3]),
            // a new function stands last, wherever it is in the source
            ("a new b c d", vec![0, 4, 1, 2, 3]),
            // the last one fills the gap that a removed one leaves
            ("a new c d", vec![0, 1, 2, 3]),
            ("d c new a", vec![3, 2, 1, 0]),
            // a new name can take the place of an old one
            ("a other c d", vec![0, 1, 2, 3]),
            ("c", vec![0]),
            ("", vec![]),
            // names that went are forgotten
            ("d c b a", vec![0, 1, 2, 3]),
            // a name given twice is an error for a later stage to report
            ("d c c a", vec![0, 1, 2, 3]),
        ] {
            let names: Vec<_> = names.split_whitespace().collect();
            assert_eq!(places.assign(&names), expected, "{names:?}");
        }
    }

    /// Rows that come and go one by one stand where a whole assembly of the
    /// same names puts them, and no other row moves but the last ones.
    #[test]
    fn rows_come_and_go_at_their_places() {
        let library = || vec![text_place("std", "")];
        let mut places = Places::default();
        let mut table = LayeredVec::from(library());
        for (gone, now, expected) in [
            ("", "a b c d", "a b c d"),
            ("", "e", "a b c d e"),
            // the last row fills a gap
            ("b", "", "a e c d"),
            // a new name takes the place of an old one
            ("a", "f", "f e c d"),
            ("c e", "g", "f g d"),
            ("d", "", "f g"),
            // the same name again, as another row
            ("g", "g h", "f g h"),
            ("f g h", "i", "i"),
            ("i", "", ""),
        ] {
            let words = |s: &'static str| s.split_whitespace().collect::<Vec<_>>();
            let rows = words(now)
                .into_iter()
                .map(|name| text_place(name, expected));
            let mut change = Change::default();
            change.left(words(gone).into_iter().map(str::to_owned));
            change.come(rows, |row| &row.name);
            change.settle(&places, &table).expect("free names");
            places.revise(&mut table, change);
            let names: Vec<_> = table.iter().skip(1).map(|row| row.name.as_str()).collect();
            assert_eq!(names, words(expected));
            for name in words(now) {
                let row = table.iter().find(|row| row.name == name).unwrap();
                assert_eq!(*row, text_place(name, expected));
            }
            assert!(places.cover(&table, 1));
            let order: Vec<_> = (0..names.len()).collect();
            assert_eq!(places.assign(&names), order);
        }
    }
}
