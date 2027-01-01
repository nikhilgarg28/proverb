//! What a live session keeps of the last revision of a target that checked,
//! so that an edit inside functions checks only those functions again.
use crate::keys::Key;
use crate::ty::FastMap;
use crate::{
    ExportRevision, ExportVersion, FileTypes, FnId, Incremental, Job, exposure, items::Sigs,
    replay, typed_out::SharedExport,
};
use proverb_layered::Pages;
use proverb_resolve::{BodyRevision, Def, Displacement, FileId, ItemId, ModuleId, Resolved};
use proverb_syntax::{Diagnostic, Span, hash::FastSet};
use std::{
    collections::{BTreeMap, VecDeque},
    sync::Arc,
};

/// A complete export without errors. Jobs and positions are tied to the
/// immutable declaration environment.
#[derive(Clone)]
pub(crate) struct Snapshot {
    pub source: BodyRevision,
    pub revision: ExportRevision,
    pub files: Arc<Vec<FileTypes>>,
    pub jobs: Arc<Vec<Job>>,
    /// The declaration that each job is about.
    pub sites: Arc<Vec<(FileId, u32)>>,
    /// The job of each declaration.
    pub positions: Arc<FastMap<(FileId, u32), usize>>,
    /// A declaration template can give several jobs the same source
    /// position. Job numbers here are local to this immutable snapshot.
    pub generated_positions: Option<Arc<FastMap<Job, usize>>>,
    /// What each job read, but for a function whose resident export tells.
    pub reads: Pages<Option<Arc<[Key]>>>,
    /// The functions whose bodies another job read.
    pub read: Arc<FastSet<(FileId, u32)>>,
    pub reports: Reports,
    pub exposures: Arc<exposure::Index>,
    pub trees: Pages<SharedExport>,
    /// Reuse the template lookup directly on a body edit.
    pub templates: crate::templates::Templates,
    pub template_users: crate::templates::Users,
    pub calls: Pages<Vec<(u32, FnId)>>,
    pub declaring: crate::declaring_calls::Closure,
    pub revisions: Pages<Option<replay::Revision>>,
    pub incremental: Incremental,
    pub functions: usize,
}

/// The warnings of a target that has no errors, by what gives them.
#[derive(Clone, Default)]
pub(crate) struct Reports {
    /// those of each job
    pub jobs: BTreeMap<usize, Vec<(FileId, Diagnostic)>>,
    /// the calls that each job on a header found in its propositions
    pub header_calls: HeaderCalls,
    pub imports: TraitImports,
}

/// The calls written in the propositions of types and implementations, by
/// the job that found them, for each that has any.
pub(crate) type HeaderCalls = BTreeMap<usize, (FileId, Vec<(u32, FnId)>)>;

impl Reports {
    pub fn is_empty(&self) -> bool {
        self.jobs.is_empty() && self.imports.uses.iter().all(|import| import.used)
    }

    /// Keep the calls that a job found in the propositions of a header.
    pub fn header_calls(&mut self, job: usize, file: FileId, calls: Vec<(u32, FnId)>) {
        if calls.is_empty() {
            self.header_calls.remove(&job);
        } else {
            self.header_calls.insert(job, (file, calls));
        }
    }

    /// Follow what stands outside the functions that changed.
    pub fn project(&mut self, change: &Displacement) -> Option<()> {
        for (file, d) in self.jobs.values_mut().flatten() {
            *d = d.moved(|span| change.project(*file, span))?;
        }
        Some(())
    }

    pub fn files(&self, resolved: &Resolved) -> Vec<FileTypes> {
        let mut files: Vec<_> = (resolved.world.files.iter())
            .map(|_| FileTypes::default())
            .collect();
        let jobs = self.jobs.values().flatten().cloned();
        for (file, d) in jobs.chain(
            self.imports
                .unused(resolved, |f| resolved.world.beside_std(f)),
        ) {
            files[file.0 as usize].diags.push(d);
        }
        for file in &mut files {
            file.order();
        }
        files
    }
}

impl FileTypes {
    /// Put the reports in the order of the text.
    pub(crate) fn order(&mut self) {
        self.diags.sort_by_key(|d| d.primary.span.start);
        // a declaration's error is found at each use that expands it
        self.diags.dedup();
        self.locals.sort_by_key(|(s, _, _)| s.start);
    }
}

/// Which of the trait imports that no name used a method call goes through
/// (RFC 0050 U1): resolution leaves them here, since only the checked calls
/// show which methods went through which trait.
#[derive(Clone, Default)]
pub(crate) struct TraitImports {
    /// how many calls of a module go through each trait it imports
    calls: Arc<FastMap<(ModuleId, ItemId), u32>>,
    /// one per import, in the order of resolution's list
    uses: Vec<ImportUse>,
}

#[derive(Clone, Copy)]
struct ImportUse {
    /// the function around the block that has the import
    within: Option<(FileId, u32)>,
    used: bool,
}

/// The calls that a function makes: where, and of what.
type Calls = [(u32, FnId)];

/// Each call of a trait's member, or of a member of its implementation: the
/// call and the trait. The calls can be those of an earlier revision.
fn through<'a>(sigs: &'a Sigs, calls: &'a Calls) -> impl Iterator<Item = (u32, ItemId)> + 'a {
    calls.iter().filter_map(|&(node, function)| {
        let callee = sigs.fns.original(function.0 as usize)?;
        let trait_id = callee.trait_owner.or_else(|| {
            let owner = &sigs.impls[callee.owner?.0 as usize];
            match owner.interface {
                Some((Def::Item(id), _)) => Some(id),
                _ => None,
            }
        });
        Some((node, trait_id?))
    })
}

/// The calls that each function of a program makes.
#[derive(Clone)]
pub struct MadeCalls {
    sigs: Arc<Sigs>,
    table: CallTable,
}

/// The same without the functions, which a session changes in place.
#[derive(Clone)]
pub struct CallTable {
    /// The numbers of functions mean the same in all revisions of an export.
    version: ExportVersion,
    calls: Pages<Vec<(u32, FnId)>>,
}

/// The traits, each with a module, of which a method is called in that
/// module by one function.
pub struct Through {
    pub number: usize,
    pub file: FileId,
    pub node: u32,
    pub called: Vec<(ModuleId, ItemId)>,
}

impl MadeCalls {
    /// Those of a program that was checked for export.
    pub fn of(checked: &crate::Checked) -> Option<Self> {
        Some(Self {
            sigs: checked.sigs.clone(),
            table: CallTable {
                version: checked.export_version(),
                calls: checked.exported_calls.clone()?,
            },
        })
    }

    pub fn table(&self) -> &CallTable {
        &self.table
    }

    /// The functions that call a method of one of `traits` in its module.
    pub fn through(
        &self,
        resolved: &Resolved,
        traits: &FastSet<(ModuleId, ItemId)>,
        threads: usize,
    ) -> Vec<Through> {
        if traits.is_empty() {
            return Vec::new();
        }
        let modules: FastSet<ModuleId> = traits.iter().map(|(module, _)| *module).collect();
        const RUN: usize = 1024;
        let len = self.table.calls.len();
        let found = proverb_work::map_items(len.div_ceil(RUN), threads, |run| {
            let numbers = run * RUN..len.min((run + 1) * RUN);
            let found = numbers.filter_map(|i| {
                if self.table.calls[i].is_empty() {
                    return None;
                }
                let module = |file| resolved.world.file(file).module;
                (self.sigs.fns.original(i))
                    .is_some_and(|function| modules.contains(&module(function.file)))
                    .then(|| self.through_one(resolved, traits, i))?
            });
            found.collect::<Vec<_>>()
        });
        found.into_iter().flatten().collect()
    }

    /// The entry of `through` for the function of this number, if it has one.
    pub fn through_one(
        &self,
        resolved: &Resolved,
        traits: &FastSet<(ModuleId, ItemId)>,
        number: usize,
    ) -> Option<Through> {
        // its file and node, which no movement in the file changes
        let function = self.sigs.fns.original(number)?;
        let module = resolved.world.file(function.file).module;
        let called = self.among(traits, module, self.table.calls.get(number)?);
        (!called.is_empty()).then_some(Through {
            number,
            file: function.file,
            node: function.node,
            called,
        })
    }

    /// The numbers of the functions that do not make the calls that they
    /// made in an earlier revision. None if this is not a later one.
    pub fn changed_since(&self, before: &CallTable) -> Option<Vec<usize>> {
        let (now, then) = (&self.table.version, &before.version);
        now.edits(then)
            .then(|| self.table.calls.changed_positions(&before.calls))
    }

    fn among(
        &self,
        traits: &FastSet<(ModuleId, ItemId)>,
        module: ModuleId,
        made: &Calls,
    ) -> Vec<(ModuleId, ItemId)> {
        let called = through(&self.sigs, made).map(|(_, id)| (module, id));
        let mut called: Vec<_> = called.filter(|call| traits.contains(call)).collect();
        called.sort_unstable_by_key(|(_, id)| *id);
        called.dedup();
        called
    }
}

impl TraitImports {
    /// `callees` holds the calls of each function, `headers` those of the
    /// propositions outside functions.
    pub fn new<'a>(
        resolved: &Resolved,
        sigs: &Sigs,
        callees: impl Iterator<Item = &'a Vec<(u32, FnId)>>,
        headers: &HeaderCalls,
    ) -> Self {
        let world = &resolved.world;
        let imports = &resolved.trait_imports;
        if imports.is_empty() {
            return Self::default();
        }
        let module = |file: FileId| world.file(file).module;
        let mut calls: FastMap<_, u32> = (imports.iter())
            .filter(|import| import.within.is_none())
            .map(|import| ((module(import.file), import.trait_id), 0))
            .collect();
        // the calls of the files that have imports in blocks
        let mut nearby: FastMap<_, Vec<_>> = (imports.iter())
            .filter(|import| import.within.is_some())
            .map(|import| (import.file, Vec::new()))
            .collect();
        let callees = (callees.enumerate())
            .filter(|(_, made)| !made.is_empty())
            .filter_map(|(i, made)| Some((sigs.fns.original(i)?.file, made)));
        let headers = headers.values().map(|(file, made)| (*file, made));
        for (file, made) in callees.chain(headers) {
            for (node, trait_id) in through(sigs, made) {
                if let Some(calls) = calls.get_mut(&(module(file), trait_id)) {
                    *calls += 1;
                }
                if let Some(nearby) = nearby.get_mut(&file) {
                    nearby.push((node, trait_id));
                }
            }
        }
        let uses = imports.iter().map(|import| match import.within {
            None => ImportUse {
                within: None,
                used: calls[&(module(import.file), import.trait_id)] != 0,
            },
            Some(block) => {
                let tree = &world.file(import.file).parsed.tree;
                let function = tree.function_at(block.start);
                let calls = nearby[&import.file].iter().copied();
                ImportUse {
                    within: Some((import.file, function.map_or(0, |(f, _)| f.index()))),
                    used: calls_inside(tree, block, import.trait_id, calls),
                }
            }
        });
        Self {
            uses: uses.collect(),
            calls: Arc::new(calls),
        }
    }

    /// The next revision, in which `edits` are others: each is a function
    /// that holds no other, with its calls before and now, if it was there
    /// and still is. `callees` holds the calls that each function makes now,
    /// `headers` those of the propositions outside functions, which are the
    /// same as before.
    pub fn revise(
        &self,
        resolved: &Resolved,
        sigs: &Sigs,
        edits: &[((FileId, u32), &Calls, &Calls)],
        callees: &Pages<Vec<(u32, FnId)>>,
        headers: &HeaderCalls,
    ) -> Self {
        let world = &resolved.world;
        let counted = |import: &proverb_resolve::TraitImport| {
            let key = (world.file(import.file).module, import.trait_id);
            import.within.is_some() || self.calls.contains_key(&key)
        };
        if !resolved.trait_imports.iter().all(counted) {
            return Self::new(resolved, sigs, callees.iter(), headers);
        }
        let mut calls = self.calls.clone();
        if !calls.is_empty() {
            for &((file, _), before, now) in edits {
                let mut change = |made, by: i32| {
                    for (_, trait_id) in through(sigs, made) {
                        let key = (world.file(file).module, trait_id);
                        if calls.contains_key(&key) {
                            let calls = Arc::make_mut(&mut calls).get_mut(&key);
                            let calls = calls.expect("a counted trait");
                            *calls = calls.checked_add_signed(by).expect("calls counted before");
                        }
                    }
                };
                // Added first, so that no count goes below zero.
                if before != now {
                    change(now, 1);
                    change(before, -1);
                }
            }
        }
        let edit = |at: (FileId, u32)| edits.iter().find(|(edited, ..)| *edited == at);
        // Those of one function keep their order.
        let mut kept: FastMap<_, VecDeque<ImportUse>> = FastMap::default();
        for import in &self.uses {
            if let Some(within) = import.within.filter(|within| edit(*within).is_none()) {
                kept.entry(within).or_default().push_back(*import);
            }
        }
        let uses = resolved.trait_imports.iter().map(|import| {
            let file = world.file(import.file);
            let Some(block) = import.within else {
                return ImportUse {
                    within: None,
                    used: calls[&(file.module, import.trait_id)] != 0,
                };
            };
            let tree = &file.parsed.tree;
            let function = tree.function_at(block.start).map_or(0, |(f, _)| f.index());
            match edit((import.file, function)) {
                Some(&(at, _, now)) => ImportUse {
                    within: Some(at),
                    used: calls_inside(
                        tree,
                        block,
                        import.trait_id,
                        (headers.values().filter(|(file, _)| *file == at.0))
                            .flat_map(|(_, made)| through(sigs, made))
                            .chain(through(sigs, now)),
                    ),
                },
                // It stands in a function that did not change.
                None => (kept.get_mut(&(import.file, function)))
                    .and_then(VecDeque::pop_front)
                    .expect("an import of the last revision"),
            }
        });
        Self {
            uses: uses.collect(),
            calls,
        }
    }

    /// The reports of the imports that nothing used. Nothing is known of a
    /// `skipped` file, whose own check reported it.
    pub fn unused<'a>(
        &'a self,
        resolved: &'a Resolved,
        skipped: impl Fn(FileId) -> bool + 'a,
    ) -> impl Iterator<Item = (FileId, Diagnostic)> + 'a {
        (resolved.trait_imports.iter().zip(&self.uses))
            .filter(move |(import, state)| !state.used && !skipped(import.file))
            .map(|(import, _)| (import.file, import.warning.clone()))
    }
}

fn calls_inside(
    tree: &proverb_syntax::Tree,
    block: Span,
    trait_id: ItemId,
    mut calls: impl Iterator<Item = (u32, ItemId)>,
) -> bool {
    calls.any(|(node, through)| {
        let at = tree.node(node).span();
        through == trait_id && block.start <= at.start && at.end <= block.end
    })
}
