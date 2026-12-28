//! Typed fixed-expression templates. A definition has a job, body entry and
//! resident tree like a function. Its tree is private to this stage. A caller
//! is published only after its template calls have been placed.
use crate::{
    FnId, Sigs,
    ty::FastMap,
    typed_out::{SharedExport, SharedTree, Unsupported, fn_path},
};
use proverb_resolve::Resolved;
use proverb_typed::TypedDecl;
use std::sync::Arc;

impl Sigs {
    pub(crate) fn is_template(&self, i: usize) -> bool {
        !self.macro_fns.is_empty() && self.macro_fns.binary_search(&i).is_ok()
    }
}

/// There is no separate runtime declaration for a macro. Keep the job's
/// position in the retained pages for incremental checking.
pub(crate) fn visible(resolved: &Resolved, sigs: &Sigs, (_, tree): &SharedExport) -> bool {
    sigs.macro_fns.is_empty()
        || !tree.as_ref().is_ok_and(|d| {
            proverb_syntax::macros::is_macro_item(
                resolved
                    .world
                    .file(proverb_resolve::FileId(d.file))
                    .parsed
                    .tree
                    .node(d.node.0),
            )
        })
}

type Index = FastMap<String, Option<Arc<TypedDecl>>>;

#[derive(Default, Clone)]
pub(crate) struct Templates {
    by_path: Option<Arc<Index>>,
}

impl Templates {
    pub(crate) fn insert(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        i: usize,
        tree: Option<&SharedTree>,
    ) {
        let path = fn_path(resolved, sigs, FnId(i as u32));
        let value = tree.and_then(|r| r.as_ref().ok()).cloned();
        Arc::make_mut(self.by_path.get_or_insert_with(Arc::default)).insert(path, value);
    }

    pub(crate) fn place(&self, tree: &mut TypedDecl) -> Result<(), Unsupported> {
        let Some(index) = &self.by_path else {
            return Ok(());
        };
        // A missing tree is different from an ordinary call. This applies
        // equally to a macro reached through another template.
        let missing = std::cell::Cell::new(false);
        let find = |path: &str| {
            let entry = index.get(path)?;
            if entry.is_none() {
                missing.set(true);
            }
            entry.as_deref()
        };
        proverb_typed::place::place_macros(tree, 1 << 20, &find)
            .map_err(|e| Unsupported::new(e.node.0, e.what))?;
        if missing.get() {
            return Err(Unsupported::new(
                tree.node.0,
                "a use of a macro with no typed template",
            ));
        }
        Ok(())
    }
}
