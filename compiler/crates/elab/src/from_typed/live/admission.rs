//! The order in which Core admits a session's definitions and inductive
//! types: each after those that it uses. Later stages know a row by its
//! place, so an edit moves only the rows that must move, and those that
//! fill the places that others leave.
use super::super::{inductive_uses, props};
use super::*;
use proverb_core::proof_kernel::{Definition, Inductive};
use std::collections::BTreeSet;

/// The index of a row, which it keeps for the whole session.
type Id = usize;

/// The place of a row that has none, and the row at a place that is free.
const NONE: usize = usize::MAX;

#[derive(Default)]
pub(super) struct Admission {
    /// every name that a row declares, an inductive type's constructors and
    /// recursor among them
    ids: FxMap<String, Id>,
    rows: Vec<Row>,
    /// The program's own rows by place. Core admits an inductive type once
    /// it has admitted the last definition that the type needs, and those
    /// that follow the same definition in this order.
    definitions: Vec<Id>,
    inductives: Vec<Id>,
    /// how many of the library's definitions come before what each of its
    /// names stands for
    library: FxMap<String, usize>,
}

struct Row {
    inductive: bool,
    place: usize,
    /// the program's own rows that it uses, itself not among them
    uses: Vec<Id>,
    /// how many of the library's definitions come before what it uses
    after: usize,
}

/// Definitions and inductive types that an edit puts into a program.
#[derive(Default)]
pub(super) struct Logic {
    pub definitions: Vec<Definition>,
    pub inductives: Vec<Inductive>,
}

fn definition_uses(d: &Definition) -> BTreeSet<&str> {
    let mut used = d.r#type.constants();
    used.extend(d.value.constants());
    used
}

/// Some declaration needs itself.
#[derive(Debug, PartialEq)]
pub(super) struct Cycle;

impl Admission {
    pub fn of(library: &c::Program, program: &c::Program) -> Self {
        let mut own = Admission::default();
        let definitions = library.definitions.names().zip(1..);
        own.library = definitions.map(|(name, n)| (name.to_owned(), n)).collect();
        for i in library.inductives.iter() {
            let after = i.after.as_ref().and_then(|name| own.library.get(name));
            let after = after.copied().unwrap_or_default();
            own.library.insert(i.name.clone(), after);
        }
        let definitions = program.definitions.iter().skip(library.definitions.len());
        let inductives = program.inductives.iter().skip(library.inductives.len());
        let definitions: Vec<_> = definitions.collect();
        let inductives: Vec<_> = inductives.collect();
        let (definitions, inductives) = own.declare(&definitions, &inductives);
        own.append(&definitions);
        own.append(&inductives);
        own
    }

    pub fn has(&self, name: &str) -> bool {
        self.ids.contains_key(name)
    }

    /// Know these declarations. Gives the row of each, one that has no
    /// place yet if it is new.
    fn declare(
        &mut self,
        definitions: &[&Definition],
        inductives: &[&Inductive],
    ) -> (Vec<Id>, Vec<Id>) {
        let mut rows = (vec![], vec![]);
        for d in definitions {
            rows.0.push(self.row(&d.name, false));
        }
        for i in inductives {
            let id = self.row(&i.name, true);
            self.ids.extend(props::owned(i).map(|name| (name, id)));
            rows.1.push(id);
        }
        for (d, &id) in definitions.iter().zip(&rows.0) {
            (self.rows[id].uses, self.rows[id].after) = self.uses(id, definition_uses(d));
        }
        for (i, &id) in inductives.iter().zip(&rows.1) {
            (self.rows[id].uses, self.rows[id].after) = self.uses(id, inductive_uses(i));
        }
        rows
    }

    fn row(&mut self, name: &str, inductive: bool) -> Id {
        if let Some(&id) = self.ids.get(name)
            && self.rows[id].inductive == inductive
        {
            return id;
        }
        let id = self.rows.len();
        self.rows.push(Row {
            inductive,
            place: NONE,
            uses: vec![],
            after: 0,
        });
        self.ids.insert(name.to_owned(), id);
        id
    }

    /// What [`Row`] says of the names that a row uses.
    fn uses(&self, id: Id, used: BTreeSet<&str>) -> (Vec<Id>, usize) {
        let mut uses: Vec<Id> = Vec::new();
        let mut after = 0;
        for name in used {
            match (self.ids.get(name), self.library.get(name)) {
                (Some(&own), _) if own != id => uses.push(own),
                (None, Some(&n)) => after = after.max(n),
                _ => {}
            }
        }
        uses.sort_unstable();
        uses.dedup();
        (uses, after)
    }

    fn table(&mut self, inductive: bool) -> &mut Vec<Id> {
        match inductive {
            true => &mut self.inductives,
            false => &mut self.definitions,
        }
    }

    /// Put these rows after all others.
    fn append(&mut self, ids: &[Id]) {
        for &id in ids {
            let table = self.table(self.rows[id].inductive);
            table.push(id);
            self.rows[id].place = table.len() - 1;
        }
    }

    /// Whether most rows that this knows are gone.
    pub fn outgrown(&self) -> bool {
        self.rows.len() > 2 * (self.definitions.len() + self.inductives.len()) + 1024
    }

    /// Take the rows with the names `gone` out of a program and put `now`
    /// in, each in place of the one of its name if there was one. An error
    /// leaves the program as it was and this of no more use.
    pub fn revise(
        &mut self,
        library: &c::Program,
        program: &mut c::Program,
        gone: &[String],
        now: Logic,
    ) -> Result<(), Cycle> {
        let Some(now) = self.replace(library, program, gone, now) else {
            return Ok(());
        };
        let before = (self.definitions.clone(), self.inductives.clone());
        let mut holes = Vec::new();
        for name in gone {
            if let Some(id) = self.ids.remove(name) {
                holes.push(self.take(id));
            }
        }
        let definitions: Vec<_> = now.definitions.iter().collect();
        let inductives: Vec<_> = now.inductives.iter().collect();
        let (mut written, inductives) = self.declare(&definitions, &inductives);
        written.extend(inductives);

        // New rows come last, each after what it uses. Then come those that
        // now stand before something that they use.
        self.append_new(&written)?;
        let rows = self.inductives.iter().copied().filter(|&id| id != NONE);
        let mut types = self.after_uses(rows)?;
        types.retain(|&id| self.rows[id].inductive);
        let first = library.definitions.len();
        let misplaced = self.misplaced(&types, first);
        holes.extend(misplaced.iter().map(|&id| self.take(id)));
        self.append_new(&misplaced)?;
        holes.sort_unstable();
        for (inductive, place) in holes {
            self.fill(inductive, place, &types, first);
        }
        self.write(library, program, before, &types, now);
        Ok(())
    }

    /// Put declarations in the places of those of their names, if none goes
    /// and all use the same as before, so that no row has to move. Gives them
    /// back otherwise.
    fn replace(
        &self,
        library: &c::Program,
        program: &mut c::Program,
        gone: &[String],
        now: Logic,
    ) -> Option<Logic> {
        let stays = |name: &str, inductive: bool, used| {
            self.ids.get(name).is_some_and(|&id| {
                let row = &self.rows[id];
                let same = row.inductive == inductive && row.place != NONE;
                same && self.uses(id, used) == (row.uses.clone(), row.after)
            })
        };
        let owns = |i: &Inductive| {
            let id = self.ids.get(&i.name);
            props::owned(i).all(|name| self.ids.get(&name) == id)
        };
        if gone.iter().any(|name| self.ids.contains_key(name))
            || !(now.definitions.iter()).all(|d| stays(&d.name, false, definition_uses(d)))
            || !(now.inductives.iter()).all(|i| stays(&i.name, true, inductive_uses(i)) && owns(i))
        {
            return Some(now);
        }
        for d in now.definitions {
            let at = library.definitions.len() + self.rows[self.ids[&d.name]].place;
            if program.definitions.get(at) != Some(&d) {
                program.definitions.set(at, d);
            }
        }
        for mut i in now.inductives {
            let at = library.inductives.len() + self.rows[self.ids[&i.name]].place;
            i.after = program.inductives[at].after.clone();
            if program.inductives[at] != i {
                program.inductives.set(at, i);
            }
        }
        None
    }

    /// Leave the place of a row free.
    fn take(&mut self, id: Id) -> (bool, usize) {
        let row = &mut self.rows[id];
        let (inductive, place) = (row.inductive, std::mem::replace(&mut row.place, NONE));
        self.table(inductive)[place] = NONE;
        (inductive, place)
    }

    /// Append those of these that have no place, each after what it uses.
    fn append_new(&mut self, ids: &[Id]) -> Result<(), Cycle> {
        let mut last = self.after_uses(ids.iter().copied())?;
        last.retain(|&id| self.rows[id].place == NONE);
        self.append(&last);
        Ok(())
    }

    /// These rows and all that they use, each after what it uses.
    fn after_uses(&self, ids: impl Iterator<Item = Id>) -> Result<Vec<Id>, Cycle> {
        #[derive(Clone, Copy, PartialEq)]
        enum State {
            New,
            Open,
            Done,
        }
        let mut states = vec![State::New; self.rows.len()];
        let mut out = Vec::new();
        let mut open: Vec<(Id, usize)> = Vec::new();
        for root in ids {
            if states[root] == State::New {
                states[root] = State::Open;
                open.push((root, 0));
            }
            while let Some((id, next)) = open.last_mut() {
                let Some(&used) = self.rows[*id].uses.get(*next) else {
                    states[*id] = State::Done;
                    out.push(*id);
                    open.pop();
                    continue;
                };
                *next += 1;
                match states[used] {
                    State::New => {
                        states[used] = State::Open;
                        open.push((used, 0));
                    }
                    State::Open => return Err(Cycle),
                    State::Done => {}
                }
            }
        }
        Ok(out)
    }

    /// How many definitions, the library's among them, come before what
    /// uses each inductive type. `types` has each after those that it uses.
    fn times(&self, types: &[Id], library: usize) -> Vec<usize> {
        let mut times = vec![0; self.rows.len()];
        for &id in types {
            let row = &self.rows[id];
            let uses = row.uses.iter().map(|&used| match &self.rows[used] {
                row if row.inductive => times[used],
                row => (library + 1).saturating_add(row.place),
            });
            times[id] = uses.fold(row.after, usize::max);
        }
        times
    }

    /// The rows that stand before something that they use, now or when the
    /// others of these stand after all that stay.
    fn misplaced(&self, types: &[Id], library: usize) -> Vec<Id> {
        let times = self.times(types, library);
        let rows = &self.rows;
        // those that move, and the inductive types that wait for one
        let mut moves = vec![false; rows.len()];
        let mut waits = vec![false; rows.len()];
        let mut out = Vec::new();
        loop {
            let found = out.len();
            for &id in types {
                let (row, mut uses) = (&rows[id], rows[id].uses.iter());
                waits[id] = uses.clone().any(|&used| match rows[used].inductive {
                    true => waits[used],
                    false => moves[used],
                });
                let mut late = |used: &Id| {
                    let used = (&rows[*used], moves[*used]);
                    used.0.inductive && (used.1 || used.0.place > row.place)
                };
                if !moves[id] && uses.any(&mut late) {
                    moves[id] = true;
                    out.push(id);
                }
            }
            for &id in self.definitions.iter().filter(|&&id| id != NONE) {
                let row = &rows[id];
                let late = |&used: &Id| match &rows[used] {
                    r if r.inductive => waits[used] || times[used] > library + row.place,
                    r => moves[used] || r.place > row.place,
                };
                if !moves[id] && row.uses.iter().any(late) {
                    moves[id] = true;
                    out.push(id);
                }
            }
            if out.len() == found {
                return out;
            }
        }
    }

    /// Close the gap at this place of a table: the last row takes it if it
    /// uses nothing that stands after it, else something that it uses does,
    /// which leaves a gap further on.
    fn fill(&mut self, inductive: bool, mut place: usize, types: &[Id], library: usize) {
        loop {
            let table = self.table(inductive);
            while table.last() == Some(&NONE) {
                table.pop();
            }
            let Some(&last) = table.last().filter(|_| place < table.len()) else {
                return;
            };
            let times = match inductive {
                true => vec![],
                false => self.times(types, library),
            };
            let blocks = |id: Id| {
                self.rows[id].uses.iter().find_map(|&used| {
                    let row = &self.rows[used];
                    match (inductive, row.inductive) {
                        (true, false) => None,
                        (false, true) => (times[used] > library + place)
                            .then(|| self.definitions[times[used] - library - 1]),
                        _ => (row.place > place).then_some(used),
                    }
                })
            };
            let mut id = last;
            while let Some(used) = blocks(id) {
                id = used;
            }
            let from = std::mem::replace(&mut self.rows[id].place, place);
            let table = self.table(inductive);
            table[place] = id;
            table[from] = NONE;
            place = from;
        }
    }

    /// Bring the program's tables, whose rows stood as `before`, in line.
    fn write(
        &self,
        library: &c::Program,
        program: &mut c::Program,
        before: (Vec<Id>, Vec<Id>),
        types: &[Id],
        now: Logic,
    ) {
        let places = |ids: &[Id]| -> FxMap<Id, usize> { ids.iter().copied().zip(0..).collect() };
        let first = library.definitions.len();
        let old = program.definitions.clone();
        let was = places(&before.0);
        let names = now.definitions.iter().map(|d| self.ids[&d.name]);
        let names: Vec<_> = names.collect();
        let mut now_definitions: FxMap<Id, Definition> =
            names.into_iter().zip(now.definitions).collect();
        for (place, id) in self.definitions.iter().enumerate() {
            let at = first + place;
            if let Some(d) = now_definitions.remove(id) {
                if program.definitions.get(at) != Some(&d) {
                    program.definitions.set(at, d);
                }
            } else if before.0.get(place) != Some(id) {
                program.definitions.set_from(at, &old, first + was[id]);
            }
        }
        program.definitions.truncate(first + self.definitions.len());

        let times = self.times(types, first);
        let first = library.inductives.len();
        let old = program.inductives.clone();
        let was = places(&before.1);
        let names = now.inductives.iter().map(|i| self.ids[&i.name]);
        let names: Vec<_> = names.collect();
        let mut now_inductives: FxMap<Id, Inductive> =
            names.into_iter().zip(now.inductives).collect();
        for (place, id) in self.inductives.iter().enumerate() {
            let at = first + place;
            let after = times[*id].checked_sub(1);
            let after = after.map(|i| program.definitions.name(i));
            let row = now_inductives.remove(id);
            let kept = row.is_none() && before.1.get(place) == Some(id);
            if kept && program.inductives[at].after.as_deref() == after {
                continue;
            }
            let mut row = row.unwrap_or_else(|| old[first + was[id]].clone());
            row.after = after.map(str::to_owned);
            match program.inductives.get(at) {
                Some(there) if *there == row => {}
                Some(_) => program.inductives.set(at, row),
                None => program.inductives.push(row),
            }
        }
        while program.inductives.len() > first + self.inductives.len() {
            program.inductives.swap_remove(program.inductives.len() - 1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proverb_core::proof_kernel::Term;
    use std::collections::{BTreeMap, HashSet};

    /// A row by name: whether it is an inductive type, and what it uses.
    type Rows = BTreeMap<String, (bool, Vec<String>)>;

    fn term(uses: &[String]) -> Term {
        let name = |name: &String| Term::Constant {
            name: name.clone(),
            levels: vec![],
        };
        let apply = |f, arg| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(arg),
        };
        uses.iter()
            .map(name)
            .fold(Term::Sort { level: 1.into() }, apply)
    }

    fn logic<'a>(rows: impl Iterator<Item = (&'a String, &'a (bool, Vec<String>))>) -> Logic {
        let mut logic = Logic::default();
        for (name, (inductive, uses)) in rows {
            match inductive {
                true => logic.inductives.push(Inductive {
                    level_params: 0,
                    name: name.clone(),
                    params: 0,
                    r#type: term(uses).into(),
                    ctors: vec![],
                    after: None,
                    group: vec![],
                }),
                false => logic.definitions.push(Definition {
                    level_params: 0,
                    name: name.clone(),
                    r#type: Term::Sort { level: 1.into() }.into(),
                    value: term(uses).into(),
                    opaque_body: false,
                }),
            }
        }
        logic
    }

    /// Admit the program as Core does: a type once it has what this follows,
    /// before the next definition.
    fn assert_admissible(program: &c::Program, rows: &Rows) {
        let mut admitted: HashSet<&str> = HashSet::new();
        let mut types = program.inductives.iter().filter(|i| i.after.is_none());
        let used = |name: &str, uses: &Term| {
            let mut uses = uses.constants();
            uses.retain(|used| *used != name);
            uses.into_iter().map(str::to_owned).collect::<Vec<_>>()
        };
        let mut order: Vec<(&str, Vec<String>)> = Vec::new();
        order.extend(
            types
                .by_ref()
                .map(|i| (i.name.as_str(), used(&i.name, &i.r#type))),
        );
        for d in program.definitions.iter() {
            order.push((&d.name, used(&d.name, &d.value)));
            let next = program.inductives.iter();
            let next = next.filter(|i| i.after.as_ref() == Some(&d.name));
            order.extend(next.map(|i| (i.name.as_str(), used(&i.name, &i.r#type))));
        }
        for (name, uses) in &order {
            for used in uses {
                assert!(
                    admitted.contains(used.as_str()),
                    "{name} stands before {used}"
                );
            }
            assert!(admitted.insert(name), "{name} stands twice");
        }
        let (definitions, inductives) = (program.definitions.iter(), program.inductives.iter());
        let mut now = logic(rows.iter());
        let mut there: Vec<_> = definitions.cloned().collect();
        there.sort_by(|a, b| a.name.cmp(&b.name));
        now.definitions.sort_by(|a, b| a.name.cmp(&b.name));
        assert_eq!(there, now.definitions);
        let mut there: Vec<_> = inductives.cloned().collect();
        there.iter_mut().for_each(|i| i.after = None);
        there.sort_by(|a, b| a.name.cmp(&b.name));
        now.inductives.sort_by(|a, b| a.name.cmp(&b.name));
        assert_eq!(there, now.inductives);
    }

    #[test]
    fn rows_stand_after_what_they_use_through_random_edits() {
        for seed in 1..200u64 {
            let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut below = |n: usize| {
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                (state.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
            };
            let library = c::Program::default();
            let mut program = c::Program::default();
            let mut rows = Rows::new();
            // What a row uses has a lower rank, whatever the order in which
            // the two came.
            let mut ranks: BTreeMap<String, usize> = BTreeMap::new();
            let mut own = Admission::of(&library, &program);
            for step in 0..60 {
                let (mut gone, mut changed) = (Vec::new(), Vec::new());
                for _ in 0..1 + below(4) {
                    let name = format!("r{}", below(24));
                    let used = |rows: &Rows| {
                        let mut uses = rows.iter().filter(|(other, _)| **other != name);
                        uses.any(|(_, (_, uses))| uses.contains(&name))
                    };
                    if below(4) == 0 && !used(&rows) && !changed.contains(&name) {
                        if rows.remove(&name).is_some() {
                            gone.push(name);
                        }
                        continue;
                    }
                    if gone.contains(&name) {
                        continue;
                    }
                    let rank = *ranks.entry(name.clone()).or_insert_with(|| below(1000));
                    let mut uses = Vec::new();
                    for other in rows.keys() {
                        if ranks[other] < rank && below(3) == 0 {
                            uses.push(other.clone());
                        }
                    }
                    let kind = rows.get(&name).map_or(below(3) == 0, |(kind, _)| *kind);
                    rows.insert(name.clone(), (kind, uses));
                    changed.push(name);
                }
                // what another edit of this step removed is used no more
                gone.retain(|name| !rows.contains_key(name));
                let now = logic(rows.iter().filter(|(name, _)| changed.contains(name)));
                own.revise(&library, &mut program, &gone, now).unwrap();
                assert_admissible(&program, &rows);
                if step % 20 == 19 {
                    own = Admission::of(&library, &program);
                }
            }
        }
    }

    #[test]
    fn only_rows_that_must_move_do() {
        let library = c::Program::default();
        let mut program = c::Program::default();
        let uses = |names: &str| names.split_whitespace().map(str::to_owned).collect();
        let row = |name: &str, names: &str| (name.to_owned(), (false, uses(names)));
        let mut own = Admission::of(&library, &program);
        let mut edit = |gone: &[&str], now: &[(String, (bool, Vec<String>))], expected: &str| {
            let gone: Vec<_> = gone.iter().map(|name| name.to_string()).collect();
            let now = logic(now.iter().map(|(name, row)| (name, row)));
            own.revise(&library, &mut program, &gone, now).unwrap();
            let names: Vec<_> = program.definitions.names().collect();
            assert_eq!(names.join(" "), expected);
        };
        let first = [
            row("a", ""),
            row("b", "a"),
            row("c", "b"),
            row("d", ""),
            row("e", ""),
        ];
        edit(&[], &first, "a b c d e");
        edit(&[], &[row("b", "")], "a b c d e");
        // `b` waits for the new row, which takes its place, and `c` for `b`
        edit(&[], &[row("n", ""), row("b", "n")], "a n b d e c");
        edit(&["e"], &[], "a n b d c");
        edit(&["a", "d"], &[], "n b c");
    }

    #[test]
    fn a_row_that_needs_itself_is_refused() {
        let library = c::Program::default();
        let mut program = c::Program::default();
        let mut own = Admission::of(&library, &program);
        let row = |uses: &str| (false, vec![uses.to_owned()]);
        let rows = [("a".to_owned(), row("b")), ("b".to_owned(), row("a"))];
        let now = logic(rows.iter().map(|(name, row)| (name, row)));
        assert_eq!(own.revise(&library, &mut program, &[], now), Err(Cycle));
    }
}
