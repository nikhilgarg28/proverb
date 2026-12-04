//! Declaration cycles, including helper type-identity flow, are independent of
//! which defaults implementations select. Required members have no body edge.
//! Direct self recursion retains its separate structural/measure boundary.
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

#[derive(Default)]
struct Ports {
    self_type: Option<usize>,
    parameters: BTreeMap<u32, usize>,
}
impl Ports {
    fn origin(&self, receiver: &Receiver) -> Option<usize> {
        match receiver {
            Receiver::SelfType => self.self_type,
            Receiver::Local(decl) => self.parameters.get(decl).copied(),
            // Nominal identity survives erasure. Wrap<Self> is not Self, and a
            // concrete type with the same model does not become abstract Self.
            _ => None,
        }
    }
}
#[derive(Default)]
struct Sites {
    references: BTreeMap<usize, Span>,
    calls: BTreeMap<usize, Span>,
}
fn unparen(mut node: Node<'_>) -> Node<'_> {
    while node.kind() == K::ParenExpr {
        let Ok(inner) = one(node) else { break };
        node = inner;
    }
    node
}
/// A graph vertex is one source type parameter (or a default's Self), never a
/// runtime model. Helper applications carry unchanged identities to their
/// formal slots. This composes permutations without expanding function bodies
/// at every call or enumerating specialized type instantiations.
fn targets(cx: &Context<'_>, node: Node<'_>, ports: &BTreeMap<u32, Ports>) -> Vec<(usize, usize)> {
    let node = unparen(node);
    if !matches!(node.kind(), K::PathExpr | K::QualifiedExpr) {
        return vec![];
    }
    let source = &ports[&cx.function_id().0];
    if let Ok(Some(target)) = cx.traits.method_target(cx, node) {
        let Some(from) = source.origin(&target.receiver) else {
            return vec![];
        };
        let Some(to) = ports.get(&target.function.0).and_then(|p| p.self_type) else {
            return vec![];
        };
        // Direct self recursion needs the separate structural/measure check.
        return if from == to { vec![] } else { vec![(from, to)] };
    }
    let Some(segment) = node.children().filter(|n| n.kind() == K::PathSeg).last() else {
        return vec![];
    };
    let Some(token) = segment.child(K::Ident) else {
        return vec![];
    };
    let Some(Def::Item(item)) = resolved_at(cx.resolved, cx.file, token.index()) else {
        return vec![];
    };
    let Some(fid) = cx.checked.sigs.fn_of_item.get(&item) else {
        return vec![];
    };
    let Some(destination) = ports.get(&fid.0) else {
        return vec![];
    };
    let f = &cx.checked.sigs.fns[fid.0 as usize];
    let arguments = segment
        .child(K::GenericArgs)
        .map(children)
        .unwrap_or_default();
    if arguments.len() != f.generics.len() {
        return vec![]; // Ordinary elaboration diagnoses unsupported arguments.
    }
    f.generics
        .iter()
        .zip(arguments)
        .filter_map(|(formal, actual)| {
            let receiver = cx.traits.receiver(cx, actual).ok()?;
            Some((
                source.origin(&receiver)?,
                *destination.parameters.get(&formal.decl)?,
            ))
        })
        .collect()
}
fn walk(cx: &Context<'_>, node: Node<'_>, ports: &BTreeMap<u32, Ports>, sites: &mut [Sites]) {
    if node.kind() == K::CallExpr
        && let Some(target) = children(node).into_iter().find(|n| n.kind() != K::Args)
    {
        for (from, to) in targets(cx, target, ports) {
            sites[from].calls.entry(to).or_insert(target.span());
        }
    }
    if matches!(node.kind(), K::PathExpr | K::QualifiedExpr) {
        for (from, to) in targets(cx, node, ports) {
            sites[from].references.entry(to).or_insert(node.span());
        }
    }
    for child in children(node) {
        walk(cx, child, ports, sites);
    }
}
pub(in super::super) fn check(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    traits: &Traits,
    diags: &mut Vec<(FileId, Diagnostic)>,
) -> BTreeSet<u32> {
    let functions: Vec<_> = traits
        .tasks
        .iter()
        .filter_map(|(id, task)| {
            let fid = task.function?;
            let f = &checked.sigs.fns[fid.0 as usize];
            (fid.0 == *id
                && f.logic
                && f.owner.is_none()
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
    let defaults: Vec<_> = functions
        .iter()
        .copied()
        .filter(|fid| checked.sigs.fns[fid.0 as usize].trait_owner.is_some())
        .collect();
    if defaults.is_empty() {
        return BTreeSet::new();
    }
    let mut ports: BTreeMap<u32, Ports> = BTreeMap::new();
    let mut owners = defaults.clone();
    for (i, &fid) in defaults.iter().enumerate() {
        ports.entry(fid.0).or_default().self_type = Some(i);
    }
    for fid in functions {
        let f = &checked.sigs.fns[fid.0 as usize];
        if !f.generics.is_empty() {
            let entry = ports.entry(fid.0).or_default();
            for generic in &f.generics {
                entry.parameters.insert(generic.decl, owners.len());
                owners.push(fid);
            }
        }
    }
    let mut sites: Vec<_> = (0..owners.len()).map(|_| Sites::default()).collect();
    // Only reachable helper bodies need scanning. Unrelated generic helpers
    // contribute no call edge from a default, even in a large package.
    let mut pending = defaults.clone();
    let mut visited = BTreeSet::new();
    while let Some(fid) = pending.pop() {
        if !visited.insert(fid.0) {
            continue;
        }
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
        walk(&cx, body, &ports, &mut sites);
        let own = &ports[&fid.0];
        for source in own.self_type.iter().chain(own.parameters.values()) {
            pending.extend(sites[*source].references.keys().map(|&to| owners[to]));
        }
    }
    let mut invalid = BTreeSet::new();
    for definite in [true, false] {
        let edges: Vec<_> = sites
            .iter()
            .map(|site| {
                if definite {
                    &site.calls
                } else {
                    &site.references
                }
                .keys()
                .copied()
                .collect()
            })
            .collect();
        for group in components(&edges) {
            let roots: Vec<_> = group
                .iter()
                .copied()
                .filter(|i| *i < defaults.len())
                .collect();
            let Some(&root) = roots.first() else { continue };
            if !roots.iter().any(|&i| invalid.contains(&defaults[i].0)) {
                let f = &checked.sigs.fns[defaults[root].0 as usize];
                let site = if definite {
                    &sites[root].calls
                } else {
                    &sites[root].references
                };
                let (_, at) = site
                    .iter()
                    .find(|(next, _)| group.binary_search(next).is_ok())
                    .unwrap();
                let members = roots
                    .iter()
                    .map(|&i| checked.sigs.fns[defaults[i].0 as usize].name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                let helpers: BTreeSet<_> = group
                    .iter()
                    .filter(|i| **i >= defaults.len())
                    .map(|&i| owners[i].0)
                    .collect();
                let diagnostic = if definite {
                    let through_helper = !helpers.is_empty();
                    let mut diagnostic = Diagnostic::new(
                        codes::PROOF_NOT_FOUND,
                        if through_helper {
                            "logical defaults call themselves through helpers"
                        } else {
                            "logical defaults depend on one another"
                        },
                        *at,
                        if through_helper {
                            "this call leads back to a default on the same Self type"
                        } else {
                            "this member reference participates in a recursive cycle"
                        },
                    )
                    .also(
                        f.name_span,
                        "this default must be checked at its declaration",
                    )
                    .note(format!("defaults in the cycle: {members}"));
                    if through_helper {
                        let helpers = helpers
                            .iter()
                            .map(|fid| checked.sigs.fns[*fid as usize].name.as_str())
                            .collect::<Vec<_>>()
                            .join(", ");
                        diagnostic = diagnostic
                            .note(format!("helpers carrying the same source type: {helpers}"));
                    }
                    diagnostic.note("mutual logical recursion is not allowed, even when these defaults are unused or overridden")
                        .help("break the cycle with a required member proved by implementations, or use an independent logical helper")
                } else {
                    Diagnostic::new(codes::NOT_YET,
                        "the compiler cannot yet check termination through these function values", *at,
                        if helpers.is_empty() { "defaults in this group refer to each other's function values" }
                        else { "these function references can lead back to the same default" })
                        .note("storing a function does not necessarily call it; the compiler must track calls through these values")
                        .help("break the reference cycle with required members proved independently by implementations")
                };
                diags.push((f.file, diagnostic));
            }
            invalid.extend(roots.into_iter().map(|i| defaults[i].0));
        }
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
