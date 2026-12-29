//! The crates that a build resolves.

use crate::organization::{FileInput, ModuleInput, OrganizedCrate, Rows};
use crate::{CrateEdges, PackageSource, Parsed, Resolved, StdPrefix};
use std::sync::Arc;

/// Crates with the modules of each, all selected for the build. A clone
/// shares the modules, and a list of modules with one that is another one
/// shares the rest: a stage of a session finds what is new by comparing
/// pointers.
#[derive(Clone, Default)]
pub struct Inputs {
    pub crates: Vec<CrateInput>,
    /// the modules of the first crate, then those of the next
    pub files: Rows,
    /// one for each crate that is not a standard library
    pub edges: Vec<CrateEdges>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CrateInput {
    pub name: String,
    pub standard: bool,
    /// what to put before a file's path in a message
    pub shown_under: String,
    /// how many modules it has
    pub files: usize,
}

impl Inputs {
    /// Add the crate `name` after the others.
    pub fn push(&mut self, name: String, files: Rows) {
        self.crates.push(CrateInput {
            name,
            standard: false,
            shown_under: String::new(),
            files: files.len(),
        });
        if self.files.is_empty() {
            self.files = files;
        } else {
            Arc::make_mut(&mut self.files).extend(files.iter().cloned());
        }
    }

    /// Put a library before the others.
    pub fn prepend(&mut self, (library, files): (CrateInput, Vec<Arc<FileInput>>)) {
        self.crates.insert(0, library);
        Arc::make_mut(&mut self.files).splice(0..0, files);
    }

    /// Whether both have the same crates, modules and edges. Where a module
    /// is declared may have moved.
    pub fn same_places(&self, other: &Self) -> bool {
        self.crates == other.crates
            && self.edges == other.edges
            && (self.files.iter().zip(&*other.files)).all(|(a, b)| {
                Arc::ptr_eq(a, b) || a.path == b.path && a.module.same_place(&b.module)
            })
    }

    /// Resolve them after `std`, or with a library among them.
    pub fn resolve(self, std: Option<&StdPrefix>, threads: usize) -> Resolved {
        let (sources, parsed, modules, edges) = self.into_parts();
        match std {
            Some(std) => {
                crate::resolve_organized_beside(std, sources, parsed, modules, edges, threads)
            }
            None => crate::resolve_organized(sources, parsed, modules, edges, threads),
        }
    }

    pub(crate) fn into_parts(self) -> Parts {
        let mut files = Arc::unwrap_or_clone(self.files).into_iter();
        let (mut parsed, mut modules) = (Vec::new(), Vec::new());
        let sources = self.crates.into_iter().map(|input| PackageSource {
            layout: Default::default(),
            name: input.name,
            standard: input.standard,
            shown_under: input.shown_under,
            files: (files.by_ref().take(input.files))
                .map(|file| {
                    let file = Arc::unwrap_or_clone(file);
                    parsed.push(file.parsed);
                    modules.push(Some(file.module));
                    (file.path, file.text)
                })
                .collect(),
        });
        (sources.collect(), parsed, modules, self.edges)
    }
}

type Parts = (
    Vec<PackageSource>,
    Vec<Parsed>,
    Vec<Option<ModuleInput>>,
    Vec<CrateEdges>,
);

impl OrganizedCrate {
    pub fn into_rows(self) -> (CrateInput, Vec<Arc<FileInput>>) {
        let source = self.source;
        let input = CrateInput {
            name: source.name,
            standard: source.standard,
            shown_under: source.shown_under,
            files: source.files.len(),
        };
        let files = source.files.into_iter().zip(self.parsed);
        let row = |(((path, text), parsed), module)| {
            Arc::new(FileInput {
                path,
                text,
                parsed,
                module,
            })
        };
        (input, files.zip(self.modules).map(row).collect())
    }
}
