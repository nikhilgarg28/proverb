//! The program that a session assembled last. A revision that differs from
//! it in run-time functions alone replaces those rows of its tables, so
//! that everything else, and each page that holds none of them, stays the
//! very one that later stages know already.
use super::super::{Called, ElabFn, FnOrigins, bound_name, text_place};
use super::*;
use crate::entry::{self, Functions};
use proverb_core::layered::LayeredVec;
use proverb_types::Replacement;
use proverb_types::identity::Identity;
use std::borrow::Borrow;
use std::collections::HashSet;

/// Where a session keeps each function. Later stages name a function by its
/// position, so one that stays keeps its place when others are added or
/// removed, whatever their order in the source. A new function takes the
/// first free place. The first revision is in source order, as every program
/// is without a session.
#[derive(Default)]
pub(super) struct Places(FxMap<String, usize>);

/// A table of a program: the library's rows, then one for each name.
trait Table: std::ops::Index<usize, Output: Sized> {
    /// What it takes a row from.
    type Row: Borrow<Self::Output>;
    fn name(row: &Self::Output) -> &str;
    fn len(&self) -> usize;
    fn push(&mut self, row: Self::Row);
    fn set(&mut self, i: usize, row: Self::Row);
    /// Take a row away. The last one stands in its place then.
    fn take(&mut self, i: usize);
}

macro_rules! tables {
    ($($table:ty [$given:ty] { $row:pat => $name:expr })+) => {$(
        impl Table for $table {
            type Row = $given;
            fn name($row: &Self::Output) -> &str {
                $name
            }
            fn len(&self) -> usize {
                self.len()
            }
            fn push(&mut self, row: Self::Row) {
                self.push(row)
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
    c::Signatures [(String, c::FnSig)] { (name, _) => name }
    c::Bodies [c::SharedBody] { (name, _) => name }
    LayeredVec<c::StaticDecl> [c::StaticDecl] { row => &row.name }
    LayeredVec<FnOrigins> [FnOrigins] { row => &row.name }
}

impl Places {
    /// The place of each name, in the order given.
    pub fn assign(&mut self, names: &[&str]) -> Vec<usize> {
        let mut taken = vec![false; names.len()];
        let kept: Vec<_> = names
            .iter()
            .map(|&name| {
                let place = *self.0.get(name)?;
                let free = taken.get_mut(place)?;
                (!std::mem::replace(free, true)).then_some(place)
            })
            .collect();
        let mut free = (0..names.len()).filter(|&place| !taken[place]);
        let places: Vec<_> = kept
            .into_iter()
            .zip(names)
            .map(|(place, &name)| {
                place.unwrap_or_else(|| {
                    let place = free.next().expect("as many places as names");
                    self.0.insert(name.to_owned(), place);
                    place
                })
            })
            .collect();
        if self.0.len() > names.len() {
            let live: HashSet<_> = names.iter().copied().collect();
            self.0.retain(|name, _| live.contains(name.as_str()));
        }
        places
    }

    /// Whether each row of `table` after the library's has a name of its own.
    fn cover(&self, table: &impl Table, library: usize) -> bool {
        self.0.len() == table.len() - library
    }

    /// The position in `table` of the row of its own with this name.
    fn of(&self, table: &impl Table, name: &str) -> Option<usize> {
        Some(table.len().checked_sub(self.0.len())? + self.0.get(name)?)
    }

    /// Put the rows `now` into a table, each at the place of its name, and
    /// take those away whose names are `gone`. The table has a place for
    /// each name that stands, and a name can go and come back at once.
    fn revise<T: Table>(&mut self, table: &mut T, gone: &[&str], now: Vec<T::Row>) {
        let library = table.len() - self.0.len();
        let mut new = Vec::new();
        let mut back = HashSet::new();
        for row in now {
            let name = T::name(row.borrow());
            match self.0.get(name) {
                Some(place) => {
                    back.insert(name.to_owned());
                    table.set(library + place, row);
                }
                None => new.push(row),
            }
        }
        let gone = gone.iter().filter(|name| !back.contains(**name));
        let mut free: Vec<_> = gone.filter_map(|name| self.0.remove(*name)).collect();
        free.sort_unstable();
        let mut free = free.into_iter();
        for row in new {
            let name = T::name(row.borrow()).to_owned();
            let place = match free.next() {
                Some(place) => {
                    table.set(library + place, row);
                    place
                }
                None => {
                    table.push(row);
                    table.len() - 1 - library
                }
            };
            self.0.insert(name, place);
        }
        for place in free.rev() {
            table.take(library + place);
            if library + place < table.len() {
                let moved = T::name(&table[library + place]);
                *self.0.get_mut(moved).expect("a name that stands") = place;
            }
        }
    }
}

/// Unfilled assembly only. Admission is allowed to modify its own copy.
/// The typed parent and the store lineage are independent requirements.
pub(super) struct Assembly {
    version: proverb_types::ExportVersion,
    library: c::Program,
    program: c::Program,
    origins: LayeredVec<FnOrigins>,
    /// how many functions call each primitive operation
    prims: FxMap<String, u32>,
    /// The functions that an implementation names. What its trait says of
    /// them depends on how each is declared.
    members: HashSet<String>,
    /// The name of the host's entry in place of each function that has one.
    entries: FxMap<String, String>,
}

/// How a revision's functions differ from those of the program assembled
/// last.
struct Edits<'a> {
    gone: Vec<Identity>,
    changed: Vec<Edit<'a>>,
}

/// A function that is new or another one.
#[derive(Clone, Copy)]
struct Edit<'a> {
    change: &'a Replacement,
    /// whether more than its body is
    declared: bool,
}

/// What the environment said of functions before an edit, and the names of
/// those it says something else of now.
struct Headers {
    before: Vec<(String, Called)>,
    now: Vec<String>,
}

/// A function of this revision, elaborated.
struct Lowered<'a> {
    edit: Edit<'a>,
    item: Elaborated,
    dependencies: Dependencies,
}

fn function(item: &Elaborated) -> &ElabFn {
    match item {
        Elaborated::Fn(f) => f,
        _ => unreachable!("only functions are replaced"),
    }
}

fn path(d: &t::TypedDecl) -> &str {
    d.path_of(d.path)
}

/// The rows of a program that belong to single functions, besides those
/// under their names.
#[derive(Default)]
struct Shared<'a> {
    prims: BTreeMap<&'a str, (i64, Option<&'a c::FnSig>)>,
    /// the text places that go, and those that come
    gone: Vec<&'a str>,
    come: Vec<c::StaticDecl>,
}

impl<'a> Shared<'a> {
    /// A function is another one, new or gone.
    fn replace(&mut self, old: Option<&'a ElabFn>, new: Option<&'a ElabFn>) {
        for name in old.into_iter().flat_map(|f| f.prims.keys()) {
            self.prims.entry(name).or_default().0 -= 1;
        }
        for (name, sig) in new.into_iter().flat_map(|f| &f.prims) {
            let (by, known) = self.prims.entry(name).or_default();
            *by += 1;
            *known = Some(sig);
        }
        // A text's name says its function and its value.
        let has = |f: Option<&ElabFn>, text: &str| f.is_some_and(|f| f.strings.contains_key(text));
        let old_texts = old.into_iter().flat_map(|f| f.strings.keys());
        self.gone
            .extend(old_texts.map(String::as_str).filter(|text| !has(new, text)));
        let new_texts = new.into_iter().flat_map(|f| &f.strings);
        let come = new_texts.filter(|(text, _)| !has(old, text));
        self.come
            .extend(come.map(|(name, value)| text_place(name, value)));
    }
}

impl Assembly {
    /// Whether what a function's declaration says concerns its callers
    /// alone. A language item or a member of a trait or an implementation
    /// takes part in other declarations, and a definition that a body opens
    /// is open to all.
    fn stands_alone(&self, base: &Env, env: &Env, d: &t::TypedDecl) -> bool {
        let t::DeclKind::Fn(f) = &d.kind else {
            return false;
        };
        let path = d.path_of(d.path);
        let bound = |(path, lang): &(t::PathId, String)| {
            bound_name(lang).is_none_or(|core| base.bound.get(d.path_of(*path)) == Some(&core))
        };
        f.body.is_some()
            && !f.attrs.erased
            && f.attrs.lang.is_none()
            && d.lang.is_none()
            && !env.members.contains_key(path)
            && !self.members.contains(path)
            && d.langs.iter().all(bound)
            && (d.opened_bodies.iter()).all(|&p| !env.source_logic.contains_key(d.path_of(p)))
    }
}

/// Whether two results of one function differ in their bodies alone. The
/// proofs that a signature leaves to the search are found once, and the
/// forwarding body of a restated contract reads the signature alone.
fn same_declaration(a: &ElabFn, b: &ElabFn) -> bool {
    let forwards =
        |f: &ElabFn| (f.adapter.as_ref()).map(|pair| (pair.sig.clone(), pair.body.clone()));
    a.name == b.name
        && a.sig == b.sig
        && a.sig_holes == b.sig_holes
        && forwards(a) == forwards(b)
        && a.body.is_some()
        && b.body.is_some()
}

impl ElaborationCache {
    /// Order a program's own functions and statics as this session keeps
    /// them, and what is known of each function in the same way.
    pub fn place(
        &mut self,
        library: &c::Program,
        program: &mut c::Program,
        origins: &mut [FnOrigins],
    ) {
        use proverb_core::layered::place;
        let own = program.fns.clients_mut();
        let names: Vec<_> = own.iter().map(|(name, _)| name.as_str()).collect();
        let places = self.functions.assign(&names);
        place(own, places);
        let names = program.bodies.names().skip(library.bodies.len());
        let places = self.bodies.assign(&names.collect::<Vec<_>>());
        program.bodies.place_clients(places);
        let own = &mut program.statics.suffix_mut()[..];
        let names: Vec<_> = own.iter().map(|s| s.name.as_str()).collect();
        let places = self.statics.assign(&names);
        place(own, places);
        let names: Vec<_> = origins.iter().map(|o| o.name.as_str()).collect();
        let places = self.origins.assign(&names);
        place(origins, places);
    }

    /// The position of one of the functions that `program` has after the
    /// library's, if it is the program that this session elaborated last.
    pub fn position(&self, program: &c::Program, name: &str) -> Option<usize> {
        let at = self.functions.of(&program.fns, name)?;
        (at < program.fns.len() && program.fns.name(at) == name).then_some(at)
    }

    /// Keep an assembled program, so that the next revision can replace
    /// single functions in it.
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
        // Without a header per export, no edit can tell what it leaves
        // alone. A name given twice is an error for a later stage to report.
        if !old.headers
            || !self.functions.cover(&program.fns, library.fns.len())
            || !self.bodies.cover(&program.bodies, library.bodies.len())
            || !self.statics.cover(&program.statics, library.statics.len())
            || !self.origins.cover(origins, 0)
        {
            return;
        }
        let mut prims = FxMap::default();
        let mut members = HashSet::new();
        for entry in old.items.values() {
            let input = &entry.input;
            if let t::DeclKind::Impl(i) = &input.kind {
                members.extend(i.members.iter().map(|(_, f)| input.path_of(*f).to_owned()));
            }
            let Elaborated::Fn(f) = &entry.output else {
                continue;
            };
            for name in f.prims.keys() {
                match prims.get_mut(name) {
                    Some(calls) => *calls += 1,
                    None => {
                        prims.insert(name.clone(), 1);
                    }
                }
            }
        }
        program.share_clients();
        origins.share_clients();
        old.assembly = Some(Assembly {
            version,
            library: library.clone(),
            program: program.clone(),
            origins: origins.clone(),
            prims,
            members,
            entries,
        });
    }

    /// The program with the functions of this revision, when it differs
    /// from the last one in run-time functions alone. None leaves the
    /// revision to the ordinary reducer. An error is the reducer's first
    /// one, since every function before it elaborates as before.
    pub(crate) fn replace(
        &mut self,
        st: &mut Store,
        base: &Env,
        library: &c::Program,
        checked: &proverb_types::Checked,
        host: &mut entry::Host<'_>,
    ) -> Option<R<(c::Program, LayeredVec<FnOrigins>)>> {
        let old = self.previous.as_mut()?;
        let assembly = old.assembly.as_ref()?;
        let edits = checked.edits_since(&assembly.version)?;
        if !old.same_store(st) || old.base.as_deref() != Some(base) || &assembly.library != library
        {
            return None;
        }
        let edits = old.edits(assembly, base, &self.functions, edits)?;
        let headers = old.declare(st, &edits);
        let lowered = match old.lower(st, &edits.changed) {
            Some(Ok(lowered)) => lowered,
            // Nothing of a failed revision becomes a parent of the next.
            failed => {
                old.withdraw(headers);
                return failed.map(|e| e.map(|_| unreachable!("a revision that failed")));
            }
        };
        let declared = !headers.before.is_empty() || !headers.now.is_empty();

        let mut shared = Shared::default();
        for key in &edits.gone {
            shared.replace(Some(function(&old.items[key].output)), None);
        }
        for new in &lowered {
            let before = old.items.get(&new.edit.change.key);
            let before = before.map(|entry| function(&entry.output));
            shared.replace(before, Some(function(&new.item)));
        }
        let assembly = old.assembly.as_mut()?;
        let program = &mut assembly.program;
        let (mut unused, mut used) = (Vec::new(), Vec::new());
        for (&name, &(by, sig)) in &shared.prims {
            let calls = assembly.prims.entry(name.to_owned()).or_default();
            let before = std::mem::replace(
                calls,
                u32::try_from(i64::from(*calls) + by).expect("calls counted before"),
            );
            // The library's stand in its own rows.
            let own = || library.fns.named(name).is_none();
            match (before, *calls) {
                (0, 1..) if own() => {
                    let sig = sig.expect("a primitive that a new body calls");
                    used.push((name.to_owned(), sig.clone()));
                }
                (1.., 0) if own() => unused.push(name),
                _ => {}
            }
        }
        self.statics
            .revise(&mut program.statics, &shared.gone, shared.come);
        let mut rows = used;
        let headers_now = lowered.iter().filter(|new| new.edit.declared);
        rows.extend(headers_now.map(|new| {
            let f = function(&new.item);
            (f.name.clone(), f.sig.clone())
        }));
        let mut left = unused;
        left.extend(headers.before.iter().map(|(name, _)| name.as_str()));
        self.functions.revise(&mut program.fns, &left, rows);
        let bodies = lowered.iter().map(|new| {
            let body = function(&new.item).body.as_ref();
            body.expect("a function with a body").clone()
        });
        let left: Vec<_> = (headers.before.iter())
            .map(|(name, _)| name.as_str())
            .collect();
        self.bodies
            .revise(&mut program.bodies, &left, bodies.collect());
        let origins = lowered.iter().map(|new| {
            FnOrigins::of_function(
                Some(new.edit.change.key),
                &new.edit.change.tree,
                function(&new.item),
            )
        });
        self.origins
            .revise(&mut assembly.origins, &left, origins.collect());

        // Only a function that is declared otherwise can have another entry.
        let mut complete = true;
        if declared {
            let names = left.iter().copied();
            let mut old: Vec<_> = names.filter_map(|f| assembly.entries.remove(f)).collect();
            let at = |name: &str| self.functions.of(&program.fns, name);
            let functions = Functions::kept(program, &at);
            let names = headers.now.iter().map(String::as_str);
            let now = entry::entries(&functions, names, host);
            complete = now.is_ok();
            let (mut sigs, mut bodies) = (vec![], vec![]);
            for (function, (name, sig, body)) in now.unwrap_or_default() {
                old.extend(assembly.entries.insert(function, name.clone()));
                sigs.push((name.clone(), sig));
                bodies.push(Arc::new((name, body)));
            }
            let old: Vec<_> = old.iter().map(String::as_str).collect();
            self.functions.revise(&mut program.fns, &old, sigs);
            self.bodies.revise(&mut program.bodies, &old, bodies);
        }
        assembly.version = checked.export_version();
        // Core fills its own copy. Point updates detach only the relevant pages.
        let output = (program.clone(), assembly.origins.clone());
        if !complete {
            old.assembly = None;
        }

        let fresh = lowered.len();
        for key in &edits.gone {
            old.items.remove(key);
        }
        for new in lowered {
            let change = new.edit.change;
            let entry = Entry {
                // Functions stand after everything else, in any order.
                position: usize::MAX,
                header: Header {
                    end: Some(change.end),
                    inputs: Some(change.inputs.clone()),
                },
                input: change.tree.clone(),
                output: new.item,
                dependencies: new.dependencies,
            };
            old.items.insert(change.key, Box::new(entry));
        }
        old.tag = Arc::new(());
        old.lineage = st.lineage();
        self.streamed = 0;
        self.early = 0;
        self.environment_reused = !declared;
        self.sparse = true;
        self.counts = (old.items.len() - fresh, fresh);
        Some(Ok(output))
    }

    /// Debug builds compare what `replace` left with a whole elaboration of
    /// the same revision.
    pub(crate) fn assert_environment(&self, env: &Env) {
        let old = self.previous.as_ref().expect("a revision was replaced");
        assert!(*old.env == *env, "an edit left another environment");
    }
}

impl Snapshot {
    /// The functions that differ, when their callers alone can tell.
    fn edits<'a>(
        &self,
        assembly: &Assembly,
        base: &Env,
        places: &Places,
        edits: proverb_types::Edits<'a>,
    ) -> Option<Edits<'a>> {
        let alone = |d: &t::TypedDecl| assembly.stands_alone(base, &self.env, d);
        // One that came since that revision was never in the program.
        let mut gone = edits.gone;
        gone.retain(|key| self.items.contains_key(key));
        let mut leaving = HashSet::new();
        for key in &gone {
            let input = &*self.items[key].input;
            if !alone(input) {
                return None;
            }
            leaving.insert(path(input));
        }
        let mut changed = Vec::with_capacity(edits.changed.len());
        for change in edits.changed {
            let before = self.items.get(&change.key);
            let end = Some(change.end);
            let same = before.is_some_and(|entry| {
                entry.header.end == end && same_runtime_header(&entry.input, &change.tree, end)
            });
            if !same {
                if let Some(before) = before {
                    if !alone(&before.input) {
                        return None;
                    }
                    leaving.insert(path(&before.input));
                }
                // The name of a function that stands is not free.
                let name = path(&change.tree);
                if !alone(&change.tree) || places.0.contains_key(name) && !leaving.contains(name) {
                    return None;
                }
            }
            changed.push(Edit {
                change,
                declared: !same,
            });
        }
        Some(Edits { gone, changed })
    }

    /// Have the environment say what each function declares now. All of them
    /// come before any body, which can call any of them.
    fn declare(&mut self, st: &mut Store, edits: &Edits) -> Headers {
        let declared = || edits.changed.iter().filter(|edit| edit.declared);
        let env = Arc::make_mut(&mut self.env);
        let before = (edits.gone.iter())
            .chain(declared().map(|edit| &edit.change.key))
            .filter_map(|key| {
                let name = path(&self.items.get(key)?.input);
                Some((name.to_owned(), env.withdraw(name)))
            })
            .collect();
        let mut now = Vec::new();
        let mut terms = false;
        for edit in declared() {
            let d = &*edit.change.tree;
            let t::DeclKind::Fn(f) = &d.kind else {
                unreachable!("only a run-time function stands alone");
            };
            env.declare(d, f);
            terms |= env.describe(st, d, f);
            now.push(path(d).to_owned());
        }
        if terms {
            // Functions are elaborated over the terms of their environment.
            let sealed = std::mem::take(st).seal();
            *st = Store::over_sealed(sealed.clone());
            self.terms = Some(sealed);
        }
        Headers { before, now }
    }

    /// Undo [`Snapshot::declare`].
    fn withdraw(&mut self, headers: Headers) {
        if headers.before.is_empty() && headers.now.is_empty() {
            return;
        }
        let env = Arc::make_mut(&mut self.env);
        for name in headers.now {
            env.withdraw(&name);
        }
        for (name, called) in headers.before {
            env.restore(name, called);
        }
    }

    /// Elaborate the functions that changed. None when one of them makes
    /// more of the program differ than its own rows.
    fn lower<'a>(&self, st: &mut Store, edits: &[Edit<'a>]) -> Option<R<Vec<Lowered<'a>>>> {
        let mut all = Vec::with_capacity(edits.len());
        for &edit in edits {
            let base = self.terms.as_ref()?;
            let (own, mut item, dependencies) =
                match lower(base, &self.env, &edit.change.tree, None, true) {
                    Ok(product) => product,
                    Err(e) => return Some(Err(e)),
                };
            item.ids(&mut c::ids::Moved::new(&own, st));
            let Elaborated::Fn(new) = &item else {
                return None;
            };
            let own_rows = if edit.declared {
                // An adapter, or a proof that a signature leaves to the
                // search, is more than the rows of one function.
                let plain = |f: &ElabFn| f.adapter.is_none() && f.sig_holes.is_empty();
                let before = self.items.get(&edit.change.key);
                plain(new) && before.is_none_or(|entry| plain(function(&entry.output)))
            } else {
                same_declaration(function(&self.items[&edit.change.key].output), new)
            };
            if !own_rows || new.body.is_none() {
                return None;
            }
            all.push(Lowered {
                edit,
                item,
                dependencies,
            });
        }
        Some(Ok(all))
    }
}

#[cfg(test)]
mod tests {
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
            places.revise(&mut table, &words(gone), rows.collect());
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
