//! What a transformation of the source reads of a program before it is
//! checked: every signature, and the bodies of the functions that it asks
//! for. No body's check depends on another's, so each one is what a whole
//! check finds. A live session answers from what it keeps, and tells which
//! declarations an edit can mean something else for.

use crate::advance::{Reader, Unchecked};
use crate::items::{Reader as Names, Sigs};
use crate::replay::{Declarations, ResidentBodies};
use crate::ty::FastMap;
use crate::{Bodies, Body, FnId, Job, Snapshot, TypesPrefix, body_context, check, foreign, keys};
use proverb_resolve::{FileId, Resolved};
use proverb_syntax::{Kind, hash::FastSet};
use std::sync::Arc;

/// Every signature, and the bodies of some functions.
pub struct Selected {
    pub sigs: Arc<Sigs>,
    /// In the order of the source.
    bodies: Vec<(FnId, Body)>,
    places: FastMap<FnId, usize>,
}

impl Selected {
    fn new(sigs: Arc<Sigs>, bodies: impl Iterator<Item = (FnId, Option<Body>)>) -> Self {
        let mut bodies: Vec<_> = bodies.filter_map(|(id, body)| Some((id, body?))).collect();
        bodies.sort_unstable_by_key(|(id, _)| {
            let f = &sigs.fns[id.0 as usize];
            (f.file.0, f.node)
        });
        let places = bodies.iter().enumerate().map(|(i, (id, _))| (*id, i));
        Self {
            places: places.collect(),
            bodies,
            sigs,
        }
    }

    pub fn body(&self, id: FnId) -> Option<&Body> {
        Some(&self.bodies[*self.places.get(&id)?].1)
    }

    pub fn bodies(&self) -> impl Iterator<Item = (FnId, &Body)> {
        self.bodies.iter().map(|(id, body)| (*id, body))
    }
}

/// Check only the bodies that `wanted` lists from the signatures. No errors
/// of them or of the declarations are reported.
pub fn check_selected(
    prefix: Option<&TypesPrefix>,
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    wanted: &(dyn Fn(&Sigs) -> Vec<FnId> + Sync),
) -> Selected {
    let plan = Bodies::Selected(wanted);
    let (checked, _) = crate::run(resolved, threads, true, target, None, plan, prefix);
    let bodies = (0..).map(FnId).zip(checked.bodies);
    Selected::new(checked.sigs, bodies)
}

/// Recover a single body that was not asked for.
pub fn provisional_body(resolved: &Resolved, sigs: &Sigs, id: FnId) -> Option<Body> {
    let foreign = foreign::Values::new(Names::new(resolved), sigs);
    let registers = crate::Registers::new(&resolved.world, sigs);
    let cx = body_context(Names::new(resolved), sigs, &foreign, &registers, true);
    check::check_fn(&cx, id).body
}

impl Snapshot {
    /// The functions of some files, in the order of the source. None if this
    /// has no row for one, which an implementation writes again.
    fn functions(&self, resolved: &Resolved, files: &[FileId]) -> Option<Vec<FnId>> {
        let world = &resolved.world;
        let mut functions = Vec::new();
        for &file in files {
            let nodes = world.file(file).parsed.tree.all();
            for node in nodes.filter(|n| n.kind() == Kind::FnItem) {
                if let Some(&index) = self.positions.get(&(file, node.index())) {
                    if let Job::Function(i) = self.jobs[index] {
                        functions.push(FnId(i as u32));
                    }
                } else if world.completed_in_spec(file, node.index()) {
                    return None;
                }
            }
        }
        Some(functions)
    }
}

impl ResidentBodies {
    /// The declarations of the revision that this was last advanced to.
    fn declared(&self, resolved: &Resolved) -> Option<&Declarations> {
        let source = resolved.body_revision()?;
        let saved = self.declarations.as_ref();
        saved.filter(|saved| source.same(&saved.source))
    }

    /// What was checked of that revision, if anything was.
    fn tables(&self, resolved: &Resolved) -> Option<(&Declarations, &Snapshot, &Unchecked)> {
        let saved = self.declared(resolved)?;
        let base = self.snapshot.as_ref()?;
        Some((saved, base, self.unchecked.as_ref()?))
    }

    /// The signatures of the revision that this was last advanced to.
    pub fn signatures(&self, resolved: &Resolved) -> Option<&Arc<Sigs>> {
        Some(&self.declared(resolved)?.sigs)
    }

    /// The functions of some files, in the order of the source.
    pub fn functions(&self, resolved: &Resolved, files: &[FileId]) -> Option<Vec<FnId>> {
        let saved = self.declared(resolved)?;
        if let Some((_, base, _)) = self.tables(resolved)
            && let Some(functions) = base.functions(resolved, files)
        {
            return Some(functions);
        }
        let wanted: FastSet<_> = files.iter().copied().collect();
        let all = saved.sigs.fns.locations();
        let of_these = all.filter(|(_, (file, _))| wanted.contains(file));
        let mut found: Vec<_> = of_these.map(|(id, (file, at))| (file.0, at, id)).collect();
        found.sort_unstable_by_key(|&(file, at, _)| (file, at));
        Some(found.into_iter().map(|(.., id)| id).collect())
    }

    /// The declarations that no check has seen yet as they are, or that read
    /// something which is another now, other than implementations of
    /// generated types.
    pub fn reached(&self, resolved: &Resolved) -> Option<Vec<(FileId, u32)>> {
        let (saved, base, unchecked) = self.tables(resolved)?;
        let sigs = &saved.sigs;
        let foreign = foreign::Values::new(Names::new(resolved), sigs);
        let identities = &saved.revisions.identities;
        let registers = crate::Registers::new(&resolved.world, sigs);
        let current = keys::Current::new(
            resolved,
            &saved.revisions,
            sigs,
            [
                keys::layouts(identities, &resolved.world, &foreign),
                keys::registers(identities, &resolved.world, &registers),
            ],
            sigs.impls.iter().any(|i| !i.equalities.is_empty()),
            base.incremental.locations.clone(),
        );
        let readers = unchecked.readers.iter();
        let readers = readers.filter(|reader| unchecked.reached.contains(&reader.job));
        let readers = readers.filter(|reader| !self.holds(&current, reader));
        let jobs = (unchecked.written.iter().copied()).chain(readers.map(|reader| reader.job));
        let site = |job| match job {
            Job::Function(i) => Some((sigs.fns[i].file, sigs.fns[i].node)),
            Job::Header(header) => Some(header.source(resolved, sigs)),
            Job::Associated(..) | Job::Types(_) | Job::ImplHeader(_) => None,
        };
        let reached: Option<FastSet<_>> = jobs.map(site).collect();
        Some(reached?.into_iter().collect())
    }

    /// Whether everything that the check of a function read is as it was.
    pub(crate) fn holds(&self, current: &keys::Current<'_>, reader: &Reader) -> bool {
        let Job::Function(i) = reader.job else {
            return false;
        };
        let export = self.exports[i].as_ref().filter(|_| reader.checked);
        let entry = export.map(|export| &export.entry);
        entry.is_some_and(|e| current.list(&e.keys) == Some(e.revision))
    }

    /// Check bodies against the signatures of the revision that this was
    /// last advanced to. That revision is still to be checked as a whole.
    pub fn select(&self, resolved: &Resolved, threads: usize, wanted: &[FnId]) -> Option<Selected> {
        let saved = self.declared(resolved)?;
        let foreign = foreign::Values::new(Names::new(resolved), &saved.sigs);
        let registers = crate::Registers::new(&resolved.world, &saved.sigs);
        let cx = body_context(
            Names::new(resolved),
            &saved.sigs,
            &foreign,
            &registers,
            true,
        );
        let found = proverb_resolve::in_parallel(wanted.len(), threads, |i| {
            check::check_fn(&cx, wanted[i]).body
        });
        let bodies = wanted.iter().copied().zip(found);
        Some(Selected::new(saved.sigs.clone(), bodies))
    }
}
