//! Closures, as the `proverb` command expands them before a program is checked:
//! each becomes a type that implements one of the `Invoke` traits. The code
//! that does it belongs to that command, which is no library, so it is
//! included here by its path. `code.rs` prints such a type as a closure again.

use proverb_resolve::organization::{FileInput, ModuleInput};
use proverb_resolve::resolve_organized_beside;
use proverb_resolve::{CrateEdges, FileId, PackageId, PackageSource, Resolved, Vis};
use proverb_syntax::{Diagnostic, Parsed};
use std::sync::Arc;

// The library's own module, and what it expects beside it.
#[path = "../../../../compiler/crates/driver/src/pipeline"]
#[allow(dead_code)]
mod pipeline {
    pub mod callbacks;

    /// Records of where declarations moved, which only a session needs.
    pub mod expansion {
        use proverb_syntax::{Parsed, SourceText, Tree};

        pub struct Trace;
        pub struct FileTrace<'a>(std::marker::PhantomData<&'a ()>);

        impl Trace {
            pub fn files(&mut self, files: usize) -> impl Iterator<Item = FileTrace<'_>> {
                (0..files).map(|_| FileTrace(std::marker::PhantomData))
            }
        }

        impl FileTrace<'_> {
            pub fn begin(&mut self, _: &Tree, _: usize) {}
            pub fn moved(&mut self, _: &dyn Fn(u32) -> u32) {}
            pub fn settle(&mut self, _: &mut Parsed, _: &mut SourceText) {}
        }
    }

    pub type Found = Vec<(super::FileId, super::Diagnostic)>;

    /// One round: whether it changed a file, or what is wrong.
    pub fn round(
        prefix: &proverb_sysroot::Prefix,
        resolved: &super::Resolved,
        target: proverb_target::Target,
        files: &mut [std::sync::Arc<super::FileInput>],
    ) -> Result<bool, Found> {
        let start = resolved.world.files.len() - files.len();
        let ids: Vec<_> = (start as u32..resolved.world.files.len() as u32)
            .map(super::FileId)
            .collect();
        fn scope<'a>(
            files: &'a [super::FileId],
            functions: &'a [proverb_types::FnId],
        ) -> callbacks::Scope<'a> {
            callbacks::Scope {
                files,
                functions,
                left: &[],
                threads: 1,
            }
        }
        let wanted = |sigs: &proverb_types::Sigs| {
            let functions = callbacks::functions(sigs, start);
            callbacks::readers(resolved, scope(&ids, &functions), sigs)
        };
        let checked =
            proverb_types::check_selected(Some(&prefix.types), resolved, 1, target, &wanted);
        let functions = callbacks::functions(&checked.sigs, start);
        let scope = scope(&ids, &functions);
        let round = callbacks::Round {
            scope,
            resolved,
            checked: &checked,
            names: &callbacks::Names::new(resolved, scope, &checked.sigs),
        };
        let reports = callbacks::diagnostics::validate(round);
        if !reports.is_empty() {
            return Err(reports);
        }
        Ok(callbacks::lower(
            round,
            files,
            &mut [],
            &mut expansion::Trace,
        ))
    }
}

fn module(path: &str) -> ModuleInput {
    let within = path.rsplit_once('/').map_or("", |(module, _)| module);
    let names = within.split('/').filter(|name| !name.is_empty());
    ModuleInput {
        logical_path: names.map(String::from).collect(),
        physical_path: path.into(),
        visibility: Vis::Public,
        declared_in: None,
        block: None,
    }
}

/// Resolves the program with every closure expanded.
pub fn expand(
    prefix: &proverb_sysroot::Prefix,
    target: proverb_target::Target,
    mut sources: Vec<PackageSource>,
    mut parsed: Vec<Parsed>,
) -> Resolved {
    // Each file is the module that its path names, open to every other.
    let modules: Vec<_> = sources
        .iter()
        .flat_map(|s| s.files.iter().map(|f| module(&f.0)))
        .collect();
    let packages = sources.iter().enumerate();
    let edges = CrateEdges {
        library: true,
        aliases: packages
            .map(|(i, s)| (s.name.clone(), (PackageId(i as u32), true)))
            .collect(),
    };
    loop {
        let mut resolved = resolve_organized_beside(
            &prefix.resolved,
            sources.clone(),
            parsed.clone(),
            modules.iter().cloned().map(Some).collect(),
            vec![edges.clone(); sources.len()],
            1,
        );
        if resolved.errors() > 0 || !parsed.iter().any(|p| p.tree.has_callbacks()) {
            return resolved;
        }
        let texts = sources.iter().flat_map(|s| &s.files);
        let mut files: Vec<_> = texts
            .zip(&parsed)
            .zip(&modules)
            .map(|(((path, text), parsed), module)| {
                Arc::new(FileInput {
                    path: path.clone(),
                    text: text.clone(),
                    parsed: parsed.clone(),
                    module: module.clone(),
                })
            })
            .collect();
        match pipeline::round(prefix, &resolved, target, &mut files) {
            Ok(true) => {}
            // what is left is an error of the ordinary check
            Ok(false) => return resolved,
            Err(found) => {
                for (file, d) in found {
                    resolved.files[file.0 as usize].diags.push(d);
                }
                return resolved;
            }
        }
        let texts = sources.iter_mut().flat_map(|s| &mut s.files);
        for (((_, text), parsed), file) in texts.zip(&mut parsed).zip(files) {
            *text = file.text.clone();
            *parsed = file.parsed.clone();
            // an expanded file has lost the places of its comments
            parsed.comments = proverb_syntax::parse_module(text).comments;
        }
    }
}
