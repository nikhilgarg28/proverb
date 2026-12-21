//! A live organized target. Reuse resolution only when the freshly
//! selected trees prove the declaration environment is unchanged. A
//! structural edit rebinds the affected function before publication.
//! The value of a literal in a function body is a body-checking input.

use super::{CrateEdges, PackageSource, Parsed, Resolved, StdPrefix, organization::ModuleInput};
use proverb_syntax::{Kind, Span};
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

/// A validated edit between two consecutive layouts. Positions outside
/// the replacement are translated by anchoring the suffix to its new start.
/// Only declaration spans outside the changed token may be projected.
#[derive(Clone, Copy, Debug)]
pub struct Displacement {
    file: super::FileId,
    old: Span,
    end: u32,
}

impl Displacement {
    pub fn file(self) -> super::FileId {
        self.file
    }

    pub fn moves_bytes(self) -> bool {
        self.old.end != self.end
    }

    pub fn project(self, span: Span) -> Option<Span> {
        let translate = |p: u32| {
            if p <= self.old.start {
                Some(p)
            } else {
                p.checked_sub(self.old.end)?.checked_add(self.end)
            }
        };
        Some(Span::new(translate(span.start)?, translate(span.end)?))
    }
}

/// Bounded change history. Retain the previous identity, never the
/// previous syntax or the chain of earlier revisions.
#[derive(Clone)]
pub struct BodyRevision {
    relocated: bool,
    movement: Option<(DeclarationEpoch, Displacement)>,
    id: Arc<()>,
    parent: Option<Arc<()>>,
    edits: Arc<[(super::FileId, u32)]>,
}
impl BodyRevision {
    pub fn displacement(&self, from: &DeclarationEpoch) -> Option<Displacement> {
        let (epoch, change) = self.movement.as_ref()?;
        epoch.same(from).then_some(*change)
    }

    pub fn positions_changed(&self) -> bool {
        self.relocated
    }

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
    anchors: Arc<Vec<u32>>,
    prefix: Arc<()>,
    inputs: Inputs,
    resolved: Arc<Resolved>,
}

impl ResolutionSession {
    /// The same organized standard library is fixed by compiler and target.
    pub fn resolve(
        &mut self,
        std: &StdPrefix,
        mut sources: Vec<PackageSource>,
        mut parsed: Vec<Parsed>,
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
        let mut movement = None;
        let mut rebound = None;
        if let Some(snapshot) = &mut self.0
            && Arc::ptr_eq(&std.identity, &snapshot.prefix)
            && snapshot.inputs == inputs
            && sources.iter().map(|s| s.files.len()).sum::<usize>() == parsed.len()
            && let Some(old) = Arc::get_mut(&mut snapshot.resolved)
            && old.world.files.len() == start + parsed.len()
            && sources
                .iter_mut()
                .flat_map(|s| {
                    let under = &s.shown_under;
                    s.files
                        .iter_mut()
                        .map(move |(path, text)| (under, &*path, text))
                })
                .zip(&mut parsed)
                .enumerate()
                .all(|(i, ((under, path, text), tree))| {
                    let file = &old.world.files[start + i];
                    let shown = if under.is_empty() {
                        path.clone()
                    } else {
                        format!("{under}/{path}")
                    };
                    if file.path != shown {
                        return false;
                    }
                    let id = super::FileId((start + i) as u32);
                    if file.text.len() == text.len()
                        && tree.tree.body_since(&file.parsed.tree).is_none()
                    {
                        if tree.tree.shares_layout(&file.parsed.tree) {
                            if text.same(&file.text) {
                                return true;
                            }
                            if let Some(r) = text.change_since(&file.text)
                                && let Some((item, _)) = tree.tree.function_at(r.start as u32)
                                && let Some(block) = item.child(Kind::Block)
                                && block.subtree().any(|n| {
                                    n.kind() == Kind::Int
                                        && n.span().start as usize <= r.start
                                        && n.span().end as usize >= r.end
                                })
                            {
                                edits.push((id, item.index()));
                                return true;
                            }
                        }
                        let mark = edits.len();
                        if compatible(&file.parsed, &file.text, tree, text, |node| {
                            edits.push((id, node))
                        }) {
                            return true;
                        }
                        edits.truncate(mark);
                    }
                    // Project only files whose header positions are covered below.
                    if movement.is_some() || !movable(old, id) {
                        return false;
                    }
                    let Some((node, token, end)) =
                        shifted_integer(&file.parsed, &file.text, tree, text)
                    else {
                        let Some((node, owner, change)) =
                            changed_body(id, &file.parsed, &file.text, tree, text)
                        else {
                            return false;
                        };
                        // Resolve against the candidate, restoring the previous world
                        // even on a miss. Later files may still invalidate the patch.
                        let file = &mut old.world.files[start + i];
                        std::mem::swap(&mut file.parsed, tree);
                        std::mem::swap(&mut file.text, text);
                        let uses = super::resolve::function_uses(&old.world, id, owner, node);
                        let file = &mut old.world.files[start + i];
                        std::mem::swap(&mut file.parsed, tree);
                        std::mem::swap(&mut file.text, text);
                        let Some(uses) = uses else { return false };
                        rebound = Some((id, node, uses));
                        movement = Some(change);
                        edits.push((id, node));
                        return true;
                    };
                    movement = Some(Displacement {
                        file: id,
                        old: token,
                        end,
                    });
                    edits.push((id, node));
                    true
                })
        {
            // Commit only after validating every input, including later files.
            if let Some((id, node, uses)) = rebound {
                let end = old.world.file(id).parsed.tree.node(node).end_index();
                let prior = old.files[id.0 as usize].uses.edit();
                let lo = prior.partition_point(|u| u.at < node);
                let hi = prior.partition_point(|u| u.at < end);
                prior.splice(lo..hi, uses);
            }
            let movement = movement.map(|change| {
                if change.moves_bytes() {
                    let tree = parsed[change.file.0 as usize - start].tree.clone();
                    old.world
                        .items
                        .advance(snapshot.anchors.clone(), change.file, tree);
                }
                let prior = old.epoch.replace(DeclarationEpoch(Arc::new(()))).unwrap();
                (prior, change)
            });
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
                relocated: movement.is_some(),
                movement,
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
            resolved.revision = Some(
                self.0
                    .as_ref()
                    .and_then(|snapshot| shifted_parent(snapshot, std, &inputs, &resolved, start))
                    .unwrap_or_else(|| BodyRevision {
                        id: Arc::new(()),
                        parent: None,
                        edits: Arc::default(),
                        relocated: false,
                        movement: None,
                    }),
            );
            resolved.epoch = Some(DeclarationEpoch(Arc::new(())));
        }
        let resolved = Arc::new(resolved);
        self.0 = clean.then(|| Snapshot {
            anchors: Arc::new(
                resolved
                    .world
                    .items
                    .iter()
                    .map(|item| {
                        resolved
                            .world
                            .file(item.file)
                            .parsed
                            .tree
                            .node(item.node)
                            .span()
                            .start
                    })
                    .collect(),
            ),
            prefix: std.identity.clone(),
            inputs,
            resolved: resolved.clone(),
        });
        (resolved, false)
    }
}

/// A fresh resolution can preserve declaration and node numbers while
/// moving byte positions. Require identical input organization, the same
/// selected node sequence and exactly one integer expression replacement.
/// Neither the old resolver nor its absolute spans are reused.
fn shifted_parent(
    old: &Snapshot,
    std: &StdPrefix,
    inputs: &Inputs,
    fresh: &Resolved,
    start: usize,
) -> Option<BodyRevision> {
    if !Arc::ptr_eq(&old.prefix, &std.identity)
        || old.inputs != *inputs
        || old.resolved.world.files.len() != fresh.world.files.len()
    {
        return None;
    }
    let mut edit = None;
    for (i, (a, b)) in old
        .resolved
        .world
        .files
        .iter()
        .zip(&fresh.world.files)
        .enumerate()
        .skip(start)
    {
        if a.path != b.path
            || a.parsed.ordinals != b.parsed.ordinals
            || !a.parsed.diags.is_empty()
            || !b.parsed.diags.is_empty()
        {
            return None;
        }
        if a.text == b.text {
            if !a.parsed.tree.shares_layout(&b.parsed.tree)
                && (a.parsed.tree.len() != b.parsed.tree.len()
                    || !a.parsed.tree.all().zip(b.parsed.tree.all()).all(|(x, y)| {
                        x.kind() == y.kind()
                            && x.span() == y.span()
                            && x.end_index() == y.end_index()
                    }))
            {
                return None;
            }
            continue;
        }
        if edit.is_some() {
            return None;
        }
        let (node, _, _) = shifted_integer(&a.parsed, &a.text, &b.parsed, &b.text)?;
        edit = Some((super::FileId(i as u32), node));
    }
    Some(BodyRevision {
        id: Arc::new(()),
        parent: Some(old.resolved.revision.as_ref()?.id.clone()),
        edits: Arc::from([edit?]),
        relocated: true,
        movement: None,
    })
}

fn movable(resolved: &Resolved, file: super::FileId) -> bool {
    let names = &resolved.files[file.0 as usize];
    names.local_functions.is_empty()
        && names.owned_assumptions.is_empty()
        && names.trusted_c_imports.is_empty()
        && names.import_uses.is_empty()
        && names.used_imports.is_empty()
        && names.glob_names.is_empty()
        && names.block_traits.is_empty()
        && names.trait_imports.is_empty()
        && names.signature_uses.is_empty()
        && !resolved.trait_imports.iter().any(|t| t.file == file)
        && !resolved.world.spec_blocks.contains_key(&file)
        // Inputs equality already compared every ModuleInput, including
        // parent declaration spans. Moving any of them forces resolution.
        && (resolved.world.file(file).parsed.tree.addressed()
            || resolved
                .world
                .file(file)
                .parsed
                .tree
                .root()
                .children()
                .all(|n| n.kind() == Kind::FnItem))
}

/// Compare selected syntax as well as source. Selection can hide nodes
/// even when their original bytes have not changed.
fn unchanged_tail(
    old: &proverb_syntax::SourceText,
    new: &proverb_syntax::SourceText,
    a: u32,
    b: u32,
) -> Option<bool> {
    if new.change_since(old).is_some_and(|r| r.end <= a as usize) {
        return Some(old.len().checked_sub(a as usize)? == new.len().checked_sub(b as usize)?);
    }
    Some(old.get(a as usize..)? == new.get(b as usize..)?)
}

fn changed_body(
    id: super::FileId,
    old: &Parsed,
    before: &proverb_syntax::SourceText,
    new: &Parsed,
    after: &proverb_syntax::SourceText,
) -> Option<(u32, u32, Displacement)> {
    if !old.tree.addressed()
        || !new.tree.addressed()
        || !old.diags.is_empty()
        || !new.diags.is_empty()
        || old.ordinals != new.ordinals
    {
        return None;
    }
    let range = after.change_since(before);
    let first = if let Some(r) = &range {
        r.start
    } else {
        before
            .bytes()
            .zip(after.bytes())
            .position(|(a, b)| a != b)?
    };
    let (a, parents) = old.tree.function_at(first as u32)?;
    let (b, new_parents) = new.tree.function_at(first as u32)?;
    if parents != new_parents {
        return None;
    }
    let x = a.child(Kind::Block)?;
    let y = b.child(Kind::Block)?;
    if a.index() != b.index()
        || x.index() != y.index()
        || x.span().start != y.span().start
        || first < x.span().start as usize
        || first >= x.span().end as usize
        || !unchanged_tail(before, after, x.span().end, y.span().end)?
        || x.end_index() != a.end_index()
        || y.end_index() != b.end_index()
        || x.declarations().next().is_some()
        || y.declarations().next().is_some()
    {
        return None;
    }
    let change = Displacement {
        file: id,
        old: x.span(),
        end: y.span().end,
    };
    // Require the exact parent. The parser checked the untouched suffix
    // and selection and generated reports propagated this same splice.
    let edit = new.tree.body_since(&old.tree)?.bytes();
    (edit.old() == x.span() && edit.end() == y.span().end).then_some((
        a.index(),
        parents.map_or(a.index(), |p| p[0]),
        change,
    ))
}

fn shifted_integer(
    old: &Parsed,
    before: &proverb_syntax::SourceText,
    new: &Parsed,
    after: &proverb_syntax::SourceText,
) -> Option<(u32, Span, u32)> {
    if old.ordinals != new.ordinals || !old.diags.is_empty() || !new.diags.is_empty() {
        return None;
    }
    if before.len() == after.len() || old.tree.len() != new.tree.len() {
        return None;
    }
    let range = after.change_since(before);
    let first = if let Some(r) = &range {
        r.start
    } else {
        before
            .bytes()
            .zip(after.bytes())
            .position(|(a, b)| a != b)?
    };
    let (item, _) = old.tree.function_at(first as u32)?;
    let body = item.child(Kind::Block)?;
    let int = (body.index()..body.end_index()).find_map(|i| {
        let lit = old.tree.node(i);
        if lit.kind() != Kind::Lit {
            return None;
        }
        let token = lit.child(Kind::Int)?;
        let span = token.span();
        ((span.start as usize) <= first && first <= span.end as usize).then_some(token)
    })?;
    let a = int.span();
    if old.tree.addressed() != new.tree.addressed() {
        return None;
    }
    if new.tree.addressed() {
        let (fresh, _) = new.tree.function_at(first as u32)?;
        if fresh.index() != item.index() || int.index() >= fresh.end_index() {
            return None;
        }
    }
    let b = new.tree.node(int.index()).span();
    if a.start != b.start || !unchanged_tail(before, after, a.end, b.end)? {
        return None;
    }
    let shift = |pos: u32| {
        if pos <= a.start {
            Some(pos)
        } else {
            pos.checked_sub(a.end)?.checked_add(b.end)
        }
    };
    // On a direct projection the parser already checked every changed
    // edge. Still compare both source slices, since the resolver may have
    // skipped an intermediate revision with the same physical layout.
    if new
        .tree
        .edit_since(&old.tree)
        .is_some_and(|edit| edit.old() == a && edit.end() == b.end)
    {
        return Some((item.index(), a, b.end));
    }
    if !old.tree.all().zip(new.tree.all()).all(|(x, y)| {
        x.kind() == y.kind()
            && x.end_index() == y.end_index()
            && shift(x.span().start) == Some(y.span().start)
            && shift(x.span().end) == Some(y.span().end)
    }) {
        return None;
    }
    Some((item.index(), a, b.end))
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
        .flat_map(|n| {
            std::iter::once(n).chain(
                n.child(Kind::ItemList)
                    .filter(|_| n.kind() == Kind::ImplItem)
                    .into_iter()
                    .flat_map(|l| l.children()),
            )
        })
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
    #[test]
    fn numeric_width_changes_preserve_nodes_but_not_offsets() {
        let before = "fn f() -> u32 { 123u32 } fn g() -> u32 { 9u32 }";
        let accepted = |after: &str| {
            super::shifted_integer(
                &proverb_syntax::parse_module(before),
                &before.into(),
                &proverb_syntax::parse_module(after),
                &after.into(),
            )
            .is_some()
        };
        for n in ["1", "1234", "123456"] {
            assert!(accepted(&before.replace("123", n)));
        }
        for after in [
            before.replace("123", "12 + 3"),
            before.replace("123", "name"),
            before.replace("123", "12").replace("9u32", "8u32"),
            before.replace("fn g", "fn longer"),
            before.replace("123", " 123"),
        ] {
            assert!(!accepted(&after), "{after}");
        }
    }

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
