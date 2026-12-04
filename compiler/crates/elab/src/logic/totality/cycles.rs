//! Direct declaration cycles are independent of which defaults implementations
//! select. Required members have no body edge. Self recursion is checked by the
//! separate structural/measure boundary; this graph rejects mutual recursion.
use super::*;
use proverb_syntax::Span;

/// Iterative strongly connected components, without a recursion-depth limit.
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; edges.len()];
    let mut order = Vec::new();
    for root in 0..edges.len() {
        let mut pending = vec![(root, false)];
        while let Some((node, finished)) = pending.pop() {
            if finished {
                order.push(node);
            } else if !seen[node] {
                seen[node] = true;
                pending.push((node, true));
                pending.extend(edges[node].iter().rev().map(|&next| (next, false)));
            }
        }
    }
    let mut reverse = vec![Vec::new(); edges.len()];
    for (from, next) in edges.iter().enumerate() {
        for &to in next {
            reverse[to].push(from);
        }
    }
    seen.fill(false);
    let mut groups = Vec::new();
    for root in order.into_iter().rev() {
        if seen[root] {
            continue;
        }
        let mut group = Vec::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if !seen[node] {
                seen[node] = true;
                group.push(node);
                pending.extend(&reverse[node]);
            }
        }
        if group.len() > 1 {
            group.sort_unstable();
            groups.push(group);
        }
    }
    groups.sort_unstable_by_key(|group| group[0]);
    groups
}

pub(in super::super) fn check(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    traits: &Traits,
    diags: &mut Vec<(FileId, Diagnostic)>,
) -> BTreeSet<u32> {
    let defaults: Vec<_> = traits
        .tasks
        .iter()
        .filter_map(|(id, task)| {
            let fid = task.function?;
            let f = &checked.sigs.fns[fid.0 as usize];
            (fid.0 == *id
                && f.logic
                && f.owner.is_none()
                && f.trait_owner.is_some()
                && resolved
                    .world
                    .file(f.file)
                    .parsed
                    .tree
                    .node(f.node)
                    .child(K::Block)
                    .is_some())
            .then_some(fid)
        })
        .collect();
    let indices: BTreeMap<_, _> = defaults.iter().enumerate().map(|(i, f)| (f.0, i)).collect();
    #[derive(Default)]
    struct Sites {
        references: BTreeMap<usize, Span>,
        calls: BTreeMap<usize, Span>,
    }
    fn member(
        cx: &Context<'_>,
        mut node: Node<'_>,
        indices: &BTreeMap<u32, usize>,
    ) -> Option<usize> {
        while node.kind() == K::ParenExpr {
            node = one(node).ok()?;
        }
        if !matches!(node.kind(), K::PathExpr | K::QualifiedExpr) {
            return None;
        }
        let target = cx.traits.method_target(cx, node).ok()??;
        (target.receiver == Receiver::SelfType && target.function != cx.current)
            .then(|| indices.get(&target.function.0).copied())
            .flatten()
    }
    fn walk(cx: &Context<'_>, node: Node<'_>, indices: &BTreeMap<u32, usize>, sites: &mut Sites) {
        if node.kind() == K::CallExpr
            && let Some(target) = children(node).into_iter().find(|n| n.kind() != K::Args)
            && let Some(index) = member(cx, target, indices)
        {
            sites.calls.entry(index).or_insert(target.span());
        }
        if matches!(node.kind(), K::PathExpr | K::QualifiedExpr)
            && let Some(index) = member(cx, node, indices)
        {
            sites.references.entry(index).or_insert(node.span());
        }
        for child in children(node) {
            walk(cx, child, indices, sites);
        }
    }
    let sites: Vec<_> = defaults
        .iter()
        .map(|&fid| {
            let f = &checked.sigs.fns[fid.0 as usize];
            let body = resolved
                .world
                .file(f.file)
                .parsed
                .tree
                .node(f.node)
                .child(K::Block)
                .unwrap();
            let cx = Context::new(
                resolved,
                checked,
                names,
                traits,
                fid,
                None,
                CheckedLogicEnv::new(vec![]).unwrap(),
            );
            let mut sites = Sites::default();
            walk(&cx, body, &indices, &mut sites);
            sites
        })
        .collect();
    let edges: Vec<_> = sites
        .iter()
        .map(|site| site.calls.keys().copied().collect())
        .collect();
    let mut invalid = BTreeSet::new();
    for group in components(&edges) {
        let root = group[0];
        let f = &checked.sigs.fns[defaults[root].0 as usize];
        let (_, at) = sites[root]
            .calls
            .iter()
            .find(|(next, _)| group.binary_search(next).is_ok())
            .unwrap();
        let members = group
            .iter()
            .map(|&i| checked.sigs.fns[defaults[i].0 as usize].name.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        diags.push((f.file, Diagnostic::new(codes::PROOF_NOT_FOUND,
            "logical defaults depend on one another", *at, "this member reference participates in a recursive cycle")
            .also(f.name_span, "this default must be checked at its declaration")
            .note(format!("defaults in the cycle: {members}"))
            .note("mutual logical recursion is not allowed, even when these defaults are unused or overridden")
            .help("break the cycle with a required member proved by implementations, or use an independent logical helper")));
        invalid.extend(group.into_iter().map(|i| defaults[i].0));
    }
    // A stored function is not necessarily called. Keep potential cycles
    // unsupported until higher-order call provenance is checked, rather than
    // declaring every reference cycle to violate the language's totality rule.
    let references: Vec<_> = sites
        .iter()
        .map(|site| site.references.keys().copied().collect())
        .collect();
    for group in components(&references) {
        if !group.iter().any(|&i| invalid.contains(&defaults[i].0)) {
            let root = group[0];
            let f = &checked.sigs.fns[defaults[root].0 as usize];
            let (_, at) = sites[root]
                .references
                .iter()
                .find(|(next, _)| group.binary_search(next).is_ok())
                .unwrap();
            diags.push((f.file,Diagnostic::new(codes::NOT_YET,
                "the compiler cannot yet check termination through these function values",
                *at, "defaults in this group refer to each other's function values")
                .note("storing a function does not necessarily call it; the compiler must track calls through these values")
                .help("break the reference cycle with required members proved independently by implementations")));
        }
        invalid.extend(group.into_iter().map(|i| defaults[i].0));
    }
    invalid
}

#[cfg(test)]
mod tests {
    use super::components;
    #[test]
    fn all_three_member_graphs_match_independent_lean_closure() {
        let mut fingerprint = 0u64;
        for mask in 0..64 {
            let mut edges = vec![vec![]; 3];
            let mut bit = 0;
            for (i, row) in edges.iter_mut().enumerate() {
                for j in 0..3 {
                    if i != j {
                        if mask & (1 << bit) != 0 {
                            row.push(j);
                        }
                        bit += 1;
                    }
                }
            }
            if !components(&edges).is_empty() {
                fingerprint |= 1 << mask;
            }
        }
        // Independently obtained with Lean's finite transitive closure.
        assert_eq!(fingerprint, 18_441_395_915_721_580_704);
    }
    #[test]
    fn long_acyclic_chains_and_distinct_cycles_keep_their_nodes() {
        let mut edges: Vec<_> = (0..10_000)
            .map(|i| if i + 1 < 10_000 { vec![i + 1] } else { vec![] })
            .collect();
        assert!(components(&edges).is_empty());
        edges[9_999].push(9_998);
        assert_eq!(components(&edges), vec![vec![9_998, 9_999]]);
        assert_eq!(
            components(&[vec![1], vec![0, 2], vec![3], vec![2, 4], vec![4]]),
            vec![vec![0, 1], vec![2, 3]]
        );
    }
}
