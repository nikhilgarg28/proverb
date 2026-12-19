//! A live organized target. Reuse resolution only when the freshly
//! selected trees prove that every name, scope and declaration is unchanged.
//! The value of a literal in a function body is a body-checking input.

use super::{CrateEdges, PackageSource, Parsed, Resolved, StdPrefix, organization::ModuleInput};
use proverb_syntax::Kind;
use std::sync::Arc;

/// Process-local identity of numbered declarations and bindings. This
/// never identifies a body, even when its syntax positions are unchanged.
#[derive(Clone)]
pub struct DeclarationEpoch(Arc<()>);

impl DeclarationEpoch {
    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// Bounded change history. Retain the previous identity, never the
/// previous syntax or the chain of earlier revisions.
#[derive(Clone)]
pub struct BodyRevision {
    id: Arc<()>,
    parent: Option<Arc<()>>,
    edits: Arc<[(super::FileId, u32)]>,
}
impl BodyRevision {
    pub fn changes_since(&self, previous: &Self) -> Option<&[(super::FileId, u32)]> {
        Arc::ptr_eq(self.parent.as_ref()?, &previous.id).then_some(&self.edits)
    }
}
impl Resolved {
    pub fn body_revision(&self) -> Option<&BodyRevision> {
        self.revision.as_ref()
    }

    pub fn declaration_epoch(&self) -> Option<&DeclarationEpoch> {
        self.epoch.as_ref()
    }
}

#[derive(Default)]
pub struct ResolutionSession(Option<Snapshot>);

#[derive(PartialEq, Eq)]
struct Inputs {
    packages: Vec<(String, String, usize)>,
    modules: Vec<Option<ModuleInput>>,
    edges: Vec<CrateEdges>,
}

struct Snapshot {
    prefix: Arc<()>,
    inputs: Inputs,
    resolved: Arc<Resolved>,
}

impl ResolutionSession {
    /// The same organized standard library is fixed by compiler and target.
    pub fn resolve(
        &mut self,
        std: &StdPrefix,
        sources: Vec<PackageSource>,
        parsed: Vec<Parsed>,
        modules: Vec<Option<ModuleInput>>,
        edges: Vec<CrateEdges>,
        threads: usize,
    ) -> (Arc<Resolved>, bool) {
        assert!(sources.iter().all(|s| !s.standard));
        let inputs = Inputs {
            packages: sources
                .iter()
                .map(|s| (s.name.clone(), s.shown_under.clone(), s.files.len()))
                .collect(),
            modules,
            edges,
        };
        let start = std.resolved().world.files.len();
        let mut edits = Vec::new();
        if let Some(snapshot) = &mut self.0
            && Arc::ptr_eq(&std.identity, &snapshot.prefix)
            && snapshot.inputs == inputs
            && sources.iter().map(|s| s.files.len()).sum::<usize>() == parsed.len()
            && let Some(old) = Arc::get_mut(&mut snapshot.resolved)
            && old.world.files.len() == start + parsed.len()
            && sources
                .iter()
                .flat_map(|s| {
                    s.files
                        .iter()
                        .map(move |(path, text)| (&s.shown_under, path, text))
                })
                .zip(&parsed)
                .enumerate()
                .all(|(i, ((under, path, text), tree))| {
                    let file = &old.world.files[start + i];
                    let shown = if under.is_empty() {
                        path.clone()
                    } else {
                        format!("{under}/{path}")
                    };
                    file.path == shown
                        && compatible(&file.parsed, &file.text, tree, text, |node| {
                            edits.push((super::FileId((start + i) as u32), node))
                        })
                })
        {
            for ((file, (_, text)), tree) in old.world.files[start..]
                .iter_mut()
                .zip(sources.into_iter().flat_map(|s| s.files))
                .zip(parsed)
            {
                file.text = text;
                file.parsed = tree;
            }
            old.revision = Some(BodyRevision {
                id: Arc::new(()),
                parent: old.revision.as_ref().map(|r| r.id.clone()),
                edits: edits.into(),
            });
            return (snapshot.resolved.clone(), true);
        }
        let mut resolved = super::resolve_organized_beside(
            std,
            sources,
            parsed,
            inputs.modules.clone(),
            inputs.edges.clone(),
            threads,
        );
        let clean = resolved
            .world
            .files
            .iter()
            .zip(&resolved.files)
            .skip(start)
            .all(|(file, names)| {
                file.expansion.is_none()
                    && names.local_functions.is_empty()
                    && names.diags.is_empty()
            });
        if clean {
            resolved.revision = Some(BodyRevision {
                id: Arc::new(()),
                parent: None,
                edits: Arc::default(),
            });
            resolved.epoch = Some(DeclarationEpoch(Arc::new(())));
        }
        let resolved = Arc::new(resolved);
        self.0 = clean.then(|| Snapshot {
            prefix: std.identity.clone(),
            inputs,
            resolved: resolved.clone(),
        });
        (resolved, false)
    }
}

fn compatible(
    old: &Parsed,
    before: &str,
    new: &Parsed,
    after: &str,
    mut changed: impl FnMut(u32),
) -> bool {
    if !old.diags.is_empty()
        || !new.diags.is_empty()
        || old.ordinals != new.ordinals
        || old.comments != new.comments
        || before.len() != after.len()
        || old.tree.len() != new.tree.len()
    {
        return false;
    }
    // Token positions alone do not prove equal grouping or cfg selection.
    if !old.tree.shares_layout(&new.tree)
        && !old.tree.all().zip(new.tree.all()).all(|(a, b)| {
            a.kind() == b.kind() && a.span() == b.span() && a.end_index() == b.end_index()
        })
    {
        return false;
    }
    if before == after {
        return true;
    }
    let mut cursor = 0;
    for item in new
        .tree
        .root()
        .children()
        .filter(|n| n.kind() == Kind::FnItem)
    {
        let Some(body) = item.child(Kind::Block) else {
            continue;
        };
        let span = body.span();
        let end = span.end as usize;
        if (span.start as usize) < cursor || end > before.len() || span.start > span.end {
            return false;
        }
        if before.as_bytes()[cursor..end] == after.as_bytes()[cursor..end] {
            cursor = end;
            continue;
        }
        changed(item.index());
        for index in body.index()..body.end_index() {
            let node = new.tree.node(index);
            if node.kind() != Kind::Lit {
                continue;
            }
            let start = node.span().start as usize;
            if start < cursor
                || node.span().start > node.span().end
                || node.span().end as usize > end
                || before.as_bytes()[cursor..start] != after.as_bytes()[cursor..start]
            {
                return false;
            }
            cursor = node.span().end as usize;
        }
        if before.as_bytes()[cursor..end] != after.as_bytes()[cursor..end] {
            return false;
        }
        cursor = end;
    }
    before.as_bytes()[cursor..] == after.as_bytes()[cursor..]
}

#[cfg(test)]
mod tests {
    use super::*;
    fn accepts(a: &str, b: &str) -> bool {
        compatible(
            &proverb_syntax::parse_module(a),
            a,
            &proverb_syntax::parse_module(b),
            b,
            |_| {},
        )
    }
    #[test]
    fn value_edits_preserve_bindings_but_equal_width_is_insufficient() {
        let source = "fn f(x: u32) -> u32 { x + 10u32 }";
        assert!(accepts(source, &source.replace("10", "11")));
        for edit in [
            source.replace("10", "100"),
            source.replace("x +", "y +"),
            source.replace("x:", "y:"),
            source.replace("fn f", "fn g"),
            source.replace("+", "-"),
            source.replace("u32)", "u64)"),
            source.replace("10u32", "value"),
            source.replace("}", ")"),
        ] {
            assert!(!accepts(source, &edit), "{edit}");
        }
    }
}
