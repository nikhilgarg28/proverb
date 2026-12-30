//! Which structs, enums and unions of a program have a snapshot type, and
//! where their declarations go among the program's own. None of this is
//! trusted: the checker compares what a program has with its declarations
//! ([`super::checked`]), and the proof kernel admits it in its order.

use super::{SnapDecl, mentions_itself, owner};
use crate::chapter13::kernel::Kernel;
use crate::chapter13::terms::{TmId as Tm, named_shapes};
use crate::chapter13::{Datum, Definition, Program, Ty};
use crate::intern::{FxMap, FxSet};
use crate::layered::LayeredVec;
use crate::proof_kernel::{CheckedLogicEnv, Inductive};
use proverb_store::terms::Store;
use std::collections::BTreeSet;

/// The snapshot types of the declarations of `p` after those of `library`
/// that have one, but those of `banned` (`Program.snapDecls`). `p.snaps` is
/// the library's.
///
/// A declaration's parameters are what its fields mention, which are
/// arguments for the parameters of the fields' own declarations. So the
/// parameters start as none and grow until nothing changes, and a
/// declaration with a field that has no snapshot type goes. Only those that
/// name one which changed are looked at again.
pub fn derive(
    st: &mut Store,
    p: &Program,
    library: &Program,
    banned: &BTreeSet<String>,
) -> Vec<SnapDecl> {
    let mut program = p.clone();
    let structs = (p.structs.iter().skip(library.structs.len())).map(|d| (&d.name, true));
    let enums = (p.enums.iter().skip(library.enums.len())).map(|d| (&d.name, false));
    let mut decls: Vec<Option<SnapDecl>> = (structs.chain(enums))
        .filter(|(n, _)| !banned.contains(*n))
        .map(|(n, is_struct)| {
            Some(SnapDecl {
                name: n.clone(),
                params: vec![],
                is_struct,
                variants: vec![],
                recursive: false,
            })
        })
        .collect();
    let index: FxMap<String, usize> = (decls.iter().flatten().enumerate())
        .map(|(i, d)| (d.name.clone(), i))
        .collect();
    let mut users: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); decls.len()];
    let mut dirty: BTreeSet<usize> = (0..decls.len()).collect();
    while !dirty.is_empty() {
        program.snaps = p.snaps.clone();
        program.snaps.extend(decls.iter().flatten().cloned());
        let k = Kernel::of_types(&program);
        let mut next = BTreeSet::new();
        let mut changes = vec![];
        for i in dirty {
            let Some(old) = &decls[i] else { continue };
            let new = k.snap_template(st, &old.name);
            for (_, fields) in new.iter().flat_map(|d| &d.variants) {
                for n in named_shapes(st, fields.0) {
                    if let Some(&j) = index.get(st.name(n)) {
                        users[j].insert(i);
                    }
                }
            }
            // what it is at an instance follows from its parameters, and
            // whether it is there; the fields matter to those that read them
            let same = new.as_ref().is_some_and(|d| d.params == old.params);
            if !same {
                next.insert(i);
            }
            changes.push((i, new));
        }
        for (i, new) in changes {
            decls[i] = new;
        }
        dirty = next
            .iter()
            .flat_map(|&i| users[i].iter().copied())
            .collect();
    }
    decls.into_iter().flatten().collect()
}

/// The snapshot type that the declaration of the struct, enum or union
/// `name` has with those that `p` has for its fields, before it is known
/// whether it mentions itself.
pub fn template(st: &mut Store, p: &Program, name: &str) -> Option<SnapDecl> {
    Kernel::of_types(p).snap_template(st, name)
}

/// What is placed so far.
#[derive(Default)]
struct Sequence {
    inductives: Vec<Inductive>,
    definitions: Vec<Definition>,
    done: FxSet<String>,
    /// The snapshot types with no place in the order: a cycle of them, or
    /// one the kernel refuses.
    banned: BTreeSet<String>,
}

/// The type of a recursor that the kernel gives once the declarations so far
/// are admitted: those before a program, then its own.
pub type Recursor<'a> =
    &'a mut dyn FnMut(&mut Store, &[Inductive], &[Definition], &str, u32) -> Result<Tm, String>;

struct Order<'a> {
    program: Program,
    /// How many of the program's definitions, inductives and snapshot types
    /// are the library's.
    library: (usize, usize, usize),
    snaps: FxMap<String, usize>,
    inductives: FxMap<String, Inductive>,
    /// The definitions of the values that types have as arguments, by name,
    /// until they are placed.
    values: FxMap<String, Definition>,
    recursor: Recursor<'a>,
    placed: Vec<usize>,
    s: Sequence,
}

impl Order<'_> {
    /// Places what `names` need. `path` is what is being placed.
    fn want(&mut self, st: &mut Store, path: &mut Vec<String>, names: &BTreeSet<&str>) {
        for &c in names {
            if let Some(&i) = owner(c).and_then(|n| self.snaps.get(n)) {
                self.snap(st, path, i);
            } else if let Some(i) = self.inductives.get(c)
                && i.after.as_ref().is_none_or(|a| self.s.done.contains(a))
            {
                let i = i.clone();
                self.inductive(st, path, i);
            } else if self.values.contains_key(c) {
                self.value(st, path, c);
            }
        }
    }

    /// Places the definition of the value `name`.
    fn value(&mut self, st: &mut Store, path: &mut Vec<String>, name: &str) {
        let Some(d) = self.values.remove(name) else {
            return;
        };
        let mut uses = d.r#type.constants();
        uses.extend(d.value.constants());
        path.push(name.to_string());
        self.want(st, path, &uses);
        path.pop();
        self.s.done.insert(d.name.clone());
        self.s.definitions.push(d);
    }

    fn push(&mut self, mut i: Inductive) {
        let last = (self.s.definitions.last()).or_else(|| {
            (self.library.0.checked_sub(1)).and_then(|l| self.program.definitions.get(l))
        });
        i.after = last.map(|d| d.name.clone());
        self.s.done.insert(i.name.clone());
        self.s.inductives.push(i);
    }

    fn inductive(&mut self, st: &mut Store, path: &mut Vec<String>, i: Inductive) {
        if self.s.done.contains(&i.name) || path.contains(&i.name) {
            return;
        }
        path.push(i.name.clone());
        self.want(st, path, &named(&i));
        path.pop();
        if !self.s.done.contains(&i.name) {
            // one that comes before every definition stays there, unless it
            // names what has come after one
            let uses = named(&i);
            let first =
                (self.s.inductives.iter()).all(|j| j.after.is_none() || !uses.contains(&*j.name));
            if i.after.is_none() && self.s.definitions.is_empty() && first {
                self.s.done.insert(i.name.clone());
                self.s.inductives.push(i);
            } else {
                self.push(i);
            }
        }
    }

    fn snap(&mut self, st: &mut Store, path: &mut Vec<String>, at: usize) {
        let d = self.program.snaps[at].clone();
        let me = d.type_name();
        if self.s.done.contains(&me) || self.s.banned.contains(&d.name) {
            return;
        }
        // types that contain each other
        if let Some(from) = path.iter().position(|c| *c == me) {
            let cycle = path[from..].iter().filter_map(|c| owner(c));
            self.s.banned.extend(cycle.map(str::to_string));
            return;
        }
        let Ok(first) = d.inductive(st, self.program.types(), None) else {
            self.s.banned.insert(d.name);
            return;
        };
        let mut uses = named(&first.inductive);
        uses.remove(&*me);
        uses.retain(|c| !c.starts_with(&format!("{me}.")));
        path.push(me.clone());
        self.want(st, path, &uses);
        path.pop();
        if self.s.banned.contains(&d.name) {
            return;
        }
        // again, now that the types it names are known to mention themselves
        // or not ([`SnapDecl::cases`])
        let slot = self.library.2;
        let d = &mut self.program.snaps.suffix_mut()[at - slot];
        d.recursive = mentions_itself(&first.inductive);
        let d = d.clone();
        let made = d
            .inductive(st, self.program.types(), None)
            .and_then(|made| {
                self.push(made.inductive.clone());
                let (inductives, definitions) = (&self.s.inductives, &self.s.definitions);
                let recursor = &mut self.recursor;
                let cases = d.cases_defs(st, &made, |st, u| {
                    recursor(st, inductives, definitions, &format!("{me}.rec"), u)
                })?;
                Ok((made, cases))
            });
        let Ok((made, cases)) = made else {
            self.s.banned.insert(d.name);
            return;
        };
        for def in cases.into_iter().chain(d.get_defs(st, &made)) {
            self.s.done.insert(def.name.clone());
            self.s.definitions.push(def);
        }
        self.placed.push(at);
    }

    /// Places the inductive declarations that follow `after`.
    fn after(&mut self, st: &mut Store, after: Option<&str>) {
        let next = (self.program.inductives.iter().skip(self.library.1))
            .filter(|i| i.after.as_deref() == after)
            .cloned()
            .collect::<Vec<_>>();
        for i in next {
            self.inductive(st, &mut vec![], i);
        }
    }
}

/// The program with a snapshot type for each struct, enum and union after
/// the library `library` that has one (`Program.withSnapshots`). An inductive
/// declaration goes after the definitions it names, and a definition that
/// names a snapshot type after that type.
/// `values` are those that types have as arguments, each defined after what
/// it names.
pub fn complete(
    st: &mut Store,
    p: &Program,
    library: &Program,
    values: &[(Ty, Datum)],
    recursor: Recursor<'_>,
) -> Program {
    let sizes = (
        library.definitions.len(),
        library.inductives.len(),
        library.snaps.len(),
    );
    let mut banned = BTreeSet::new();
    loop {
        let mut program = p.clone();
        let snaps = derive(st, &program, library, &banned);
        program.snaps.extend(snaps);
        let values = crate::chapter13::values::definitions(st, &program, values).into_iter();
        let values = values.filter(|d| program.definitions.position(&d.name).is_none());
        let values: FxMap<_, _> = values.map(|d| (d.name.clone(), d)).collect();
        let mut names: Vec<String> = values.keys().cloned().collect();
        names.sort();
        let mut order = Order {
            snaps: (program.snaps.iter().enumerate().skip(sizes.2))
                .map(|(i, d)| (d.name.clone(), i))
                .collect(),
            inductives: (program.inductives.iter().skip(sizes.1))
                .map(|i| (i.name.clone(), i.clone()))
                .collect(),
            library: sizes,
            values,
            program,
            recursor: &mut *recursor,
            placed: vec![],
            s: Sequence::default(),
        };
        order.after(st, None);
        for d in (library.definitions.iter()).map(|d| d.name.clone()) {
            order.s.done.insert(d);
        }
        let ends: Vec<String> = (order.inductives.values())
            .filter_map(|i| i.after.clone())
            .filter(|a| order.s.done.contains(a))
            .collect();
        for a in ends {
            order.after(st, Some(&a));
        }
        for at in sizes.0..order.program.definitions.len() {
            let d = order.program.definitions[at].clone();
            let mut uses = d.r#type.constants();
            uses.extend(d.value.constants());
            order.want(st, &mut vec![], &uses);
            let name = d.name.clone();
            order.s.done.insert(name.clone());
            order.s.definitions.push(d);
            order.after(st, Some(&name));
        }
        for at in sizes.2..order.program.snaps.len() {
            order.snap(st, &mut vec![], at);
        }
        for name in names {
            order.value(st, &mut vec![], &name);
        }
        if !order.s.banned.is_empty() {
            banned.append(&mut order.s.banned);
            continue;
        }
        let Order {
            program,
            placed,
            mut s,
            ..
        } = order;
        // a declaration after a definition that is not there stays so, and
        // the kernel refuses it (`core.syntax.decls`)
        let left = (program.inductives.iter().skip(sizes.1))
            .filter(|i| !s.done.contains(&i.name))
            .cloned();
        s.inductives.extend(left);
        let mut out = p.clone();
        let snaps: Vec<SnapDecl> = placed.iter().map(|&i| program.snaps[i].clone()).collect();
        out.snaps.extend(snaps);
        out.inductives = replaced(&p.inductives, sizes.1, s.inductives);
        out.definitions.truncate(sizes.0);
        out.definitions.extend(s.definitions);
        return out;
    }
}

/// `list` with `own` for what is after its first `library` items.
fn replaced<T: Clone>(list: &LayeredVec<T>, library: usize, own: Vec<T>) -> LayeredVec<T> {
    let mut out = list.clone();
    let mut place = 0;
    out.retain(|_| {
        place += 1;
        place <= library
    });
    out.extend(own);
    out
}

/// [`complete`] for a program that nothing has elaborated, such as one read
/// from the Lean model's export: the kernel's constants for its trait value
/// types come first, and the proof kernel says what each recursor's type is.
/// `library` is a prefix of `p` that is checked and complete.
pub fn with_snapshots(st: &mut Store, p: &Program, library: &Program) -> Program {
    let functions = crate::chapter13::functions::Functions::new(p);
    let prepared = crate::chapter13::any::prepare_types(&functions, st, p, None, 1, false);
    let p = match &prepared {
        Ok(p) => p,
        // the checker says why
        Err(_) => p,
    };
    let reserved = &p.reserved;
    let values = crate::chapter13::values::written(p, library);
    complete(st, p, library, &values, &mut |st, is, ds, rec, u| {
        let is = library.inductives.iter().chain(is);
        let mut env = CheckedLogicEnv::with_inductives_in(st, is, vec![])?;
        env.reserve(reserved.iter());
        env.with_store(st, |env| {
            for d in library.definitions.iter().chain(ds) {
                env.admit_checked(d.clone())?;
                env.admit_following()?;
            }
            Ok::<(), String>(())
        })?;
        super::recursor_type(st, &mut env, rec, u)
    })
}

/// The constants an inductive declaration names.
fn named(i: &Inductive) -> BTreeSet<&str> {
    i.terms().flat_map(|t| t.constants()).collect()
}
