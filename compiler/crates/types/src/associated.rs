//! Declaration identities for concrete short associated paths. Candidate
//! selection never inspects the desired output or implementation bounds.
use crate::items::{Reader, is_type_node, last_segment};
use crate::ty::FastMap;
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::{Kind as K, Node};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Root {
    Data(ItemId),
    Primitive(u16),
}

/// Only expand transparent, parameter-free aliases here. The ordinary type
/// reader reports malformed aliases; an unsupported head cannot choose a trait.
pub(crate) fn root(reader: &Reader<'_>, mut def: Def) -> Option<Root> {
    let mut seen = Vec::new();
    loop {
        match def {
            Def::Builtin(i) if proverb_resolve::names::BUILTIN[i as usize].1 == "prim" => {
                return Some(Root::Primitive(i));
            }
            Def::Item(id) => {
                let item = reader.resolved.world.item(id);
                if matches!(
                    item.kind,
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Union
                ) {
                    return Some(Root::Data(id));
                }
                if item.kind != ItemKind::Type || seen.contains(&id) {
                    return None;
                }
                seen.push(id);
                let declaration = reader.tree(item.file).node(item.node);
                if declaration.child(K::Generics).is_some() {
                    return None;
                }
                let target = declaration.children().find(|n| is_type_node(n.kind()))?;
                if !plain_path(target) {
                    return None;
                }
                def = reader.def(item.file, last_segment(target)?.index())?;
            }
            _ => return None,
        }
    }
}
fn plain_path(n: Node<'_>) -> bool {
    n.kind() == K::PathType
        && n.child(K::ValueArgs).is_none()
        && !n.children().any(|s| {
            s.kind() == K::PathSeg
                && (s.child(K::GenericArgs).is_some() || s.child(K::ValueArgs).is_some())
        })
}
#[derive(Clone)]
struct Head {
    file: FileId,
    interface: ItemId,
    represented: bool,
}
#[derive(Default)]
pub(crate) struct HeadIndex {
    roots: FastMap<Root, Vec<Head>>,
    unknown: Vec<Head>,
}
impl HeadIndex {
    /// Built once, before signature collection, so later declarations work and
    /// each source lookup need not rescan the package's syntax trees.
    pub fn new(reader: &Reader<'_>) -> Self {
        let mut out = Self::default();
        for (i, _) in reader.resolved.world.files.iter().enumerate() {
            let file = FileId(i as u32);
            for declaration in reader.tree(file).all().filter(|n| n.kind() == K::ImplItem) {
                if declaration.child(K::For).is_none() {
                    continue;
                }
                let paths = declaration
                    .children()
                    .filter(|n| is_type_node(n.kind()))
                    .collect::<Vec<_>>();
                let [interface, receiver, ..] = paths.as_slice() else {
                    continue;
                };
                let Some(Def::Item(tr)) =
                    last_segment(*interface).and_then(|n| reader.def(file, n.index()))
                else {
                    continue;
                };
                let item = reader.resolved.world.item(tr);
                if item.kind != ItemKind::Interface {
                    continue;
                }
                let trait_decl = reader.tree(item.file).node(item.node);
                let receiver_root = last_segment(*receiver)
                    .and_then(|n| reader.def(file, n.index()))
                    .and_then(|d| root(reader, d));
                let head = Head {
                    file,
                    interface: tr,
                    represented: declaration.child(K::Generics).is_none()
                        && declaration.child(K::WhereClause).is_none()
                        && trait_decl.child(K::Generics).is_none()
                        && plain_path(*interface)
                        && plain_path(*receiver)
                        && receiver_root.is_some_and(|r| match r {
                            Root::Primitive(_) => true,
                            Root::Data(id) => {
                                let item = reader.resolved.world.item(id);
                                reader
                                    .tree(item.file)
                                    .node(item.node)
                                    .child(K::Generics)
                                    .is_none()
                            }
                        }),
                };
                match receiver_root {
                    Some(r) => out.roots.entry(r).or_default().push(head),
                    None if receiver.kind() == K::PathType => out.unknown.push(head),
                    _ => {} // A tuple/array head cannot match a nominal or primitive receiver.
                }
            }
        }
        out
    }
    /// None is an explicit representation gap, not permission to drop a
    /// potentially matching head and select another implementation instead.
    pub fn candidates(
        &self,
        reader: &Reader<'_>,
        file: FileId,
        receiver: Root,
        name: &str,
    ) -> Option<Vec<ItemId>> {
        let world = &reader.resolved.world;
        let here = world.file(file).module;
        let mut out = Vec::new();
        for head in self
            .roots
            .get(&receiver)
            .into_iter()
            .flatten()
            .chain(&self.unknown)
        {
            let item = world.item(head.interface);
            if !world.visible(item, file) {
                continue;
            }
            let declaration = reader.tree(item.file).node(item.node);
            let Some(member) = declaration
                .child(K::ItemList)
                .into_iter()
                .flat_map(|n| n.children())
                .find(|n| {
                    n.kind() == K::TypeItem
                        && n.child(K::Ident)
                            .is_some_and(|t| t.text(reader.text(item.file)) == name)
                })
            else {
                continue;
            };
            if !head.represented
                || world.file(head.file).module != here
                || world.file(item.file).module != here
                || member.child(K::Generics).is_some()
                || member.child(K::Params).is_some()
            {
                return None;
            }
            if !out.contains(&head.interface) {
                out.push(head.interface);
            }
        }
        Some(out)
    }
}

/// Recover closed source cycles only after the actual size-change preflight
/// rejects the complete represented query component. This graph supplies
/// diagnostic provenance; it does not replace the generic termination rule.
pub(crate) fn cycles(
    reader: &Reader<'_>,
    sigs: &crate::items::Sigs,
) -> (
    Vec<(FileId, proverb_syntax::Diagnostic)>,
    std::collections::HashSet<ItemId>,
) {
    use proverb_core::{TraitApplication, Ty};
    use std::collections::{HashSet, VecDeque};
    // Closed diagnostic evaluation: only exact, coherent heads participate.
    // A repeated active definition stops evaluation, while retaining the edge
    // that closes its cycle. Successful results are shared across query sites.
    struct Closed<'a> {
        definitions: Vec<(&'a TraitApplication, &'a str, &'a Ty)>,
        edges: Vec<Vec<usize>>,
        active: Vec<bool>,
        finished: Vec<bool>,
        values: Vec<Option<Ty>>,
    }
    impl Closed<'_> {
        fn definition(&mut self, i: usize) -> Option<Ty> {
            if self.finished[i] {
                return self.values[i].clone();
            }
            if self.active[i] {
                return None;
            }
            self.active[i] = true;
            let value = self.normalize(self.definitions[i].2, i);
            self.active[i] = false;
            self.finished[i] = true;
            self.values[i] = value.clone();
            value
        }
        fn types(&mut self, ts: &[Ty], owner: usize) -> Option<Vec<Ty>> {
            // Visit every branch even if another one already contains a
            // cycle, so independent closed components remain diagnosable.
            ts.iter()
                .map(|t| self.normalize(t, owner))
                .collect::<Vec<_>>()
                .into_iter()
                .collect()
        }
        fn normalize(&mut self, t: &Ty, owner: usize) -> Option<Ty> {
            Some(match t {
                Ty::Assoc(tr, receiver, types, indices, member, member_indices) => {
                    if !member_indices.is_empty() {
                        return None;
                    }
                    let receiver = self.normalize(receiver, owner);
                    let types = self.types(types, owner);
                    let application = TraitApplication {
                        name: tr.clone(),
                        receiver: receiver?,
                        types: types?,
                        indices: indices.clone(),
                    };
                    let i = self
                        .definitions
                        .iter()
                        .position(|(head, name, _)| **head == application && *name == member)?;
                    if !self.edges[owner].contains(&i) {
                        self.edges[owner].push(i);
                    }
                    self.definition(i)?
                }
                Ty::Apply(n, ts, is) => Ty::Apply(n.clone(), self.types(ts, owner)?, is.clone()),
                Ty::Array(t, n) => Ty::Array(Box::new(self.normalize(t, owner)?), *n),
                Ty::Slice(t) => Ty::Slice(Box::new(self.normalize(t, owner)?)),
                Ty::Ptr(t) => Ty::Ptr(Box::new(self.normalize(t, owner)?)),
                Ty::Ref(k, m, t) => Ty::Ref(k.clone(), *m, Box::new(self.normalize(t, owner)?)),
                Ty::FnPtr(ps, r) => {
                    let parts = ps
                        .iter()
                        .map(|(m, t)| Some((*m, self.normalize(t, owner)?)))
                        .collect::<Vec<_>>();
                    let result = self.normalize(r, owner);
                    Ty::FnPtr(parts.into_iter().collect::<Option<_>>()?, Box::new(result?))
                }
                Ty::ExternFn(ps, r) => {
                    let parts = self.types(ps, owner);
                    let result = self.normalize(r, owner);
                    Ty::ExternFn(parts?, Box::new(result?))
                }
                _ => t.clone(),
            })
        }
    }
    fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
        let mut seen = vec![false; edges.len()];
        let mut order = Vec::new();
        for first in 0..edges.len() {
            let mut stack = vec![(first, false)];
            while let Some((node, done)) = stack.pop() {
                if done {
                    order.push(node);
                    continue;
                }
                if seen[node] {
                    continue;
                }
                seen[node] = true;
                stack.push((node, true));
                stack.extend(edges[node].iter().rev().map(|n| (*n, false)));
            }
        }
        let mut reverse = vec![Vec::new(); edges.len()];
        for (i, es) in edges.iter().enumerate() {
            for &j in es {
                reverse[j].push(i);
            }
        }
        seen.fill(false);
        let mut result = Vec::new();
        for node in order.into_iter().rev() {
            if seen[node] {
                continue;
            }
            let mut group = Vec::new();
            let mut stack = vec![node];
            while let Some(i) = stack.pop() {
                if seen[i] {
                    continue;
                }
                seen[i] = true;
                group.push(i);
                stack.extend(&reverse[i]);
            }
            if group.len() > 1 || edges[node].contains(&node) {
                group.sort_unstable();
                result.push(group);
            }
        }
        result.sort_by_key(|g| g[0]);
        result
    }
    fn cycle_path(edges: &[Vec<usize>], group: &[usize]) -> Vec<usize> {
        let first = group[0];
        let members: HashSet<_> = group.iter().copied().collect();
        let mut parents = vec![None; edges.len()];
        let mut queue = VecDeque::from([first]);
        parents[first] = Some(first);
        while let Some(node) = queue.pop_front() {
            for &next in &edges[node] {
                if !members.contains(&next) {
                    continue;
                }
                if next == first {
                    let mut path = vec![node];
                    let mut current = node;
                    while current != first {
                        current = parents[current].unwrap();
                        path.push(current);
                    }
                    path.reverse();
                    path.push(first);
                    return path;
                }
                if parents[next].is_none() {
                    parents[next] = Some(node);
                    queue.push_back(next);
                }
            }
        }
        vec![]
    }
    let mut errors = Vec::new();
    let mut rejected = HashSet::new();
    for program in crate::queries::nonterminating_components(reader, sigs) {
        let mut nodes = Vec::new();
        for declaration in &program.generics.impls {
            if !declaration.parameters.is_empty() {
                continue;
            }
            let Some(index) = declaration
                .name
                .strip_prefix("source implementation ")
                .and_then(|n| n.parse::<usize>().ok())
            else {
                continue;
            };
            for associated in &declaration.associated {
                let Some(source) = sigs.impls[index]
                    .associated
                    .iter()
                    .find(|a| a.name == associated.name)
                else {
                    continue;
                };
                nodes.push((index, source, declaration, associated));
            }
        }
        nodes.sort_by_key(|(index, source, _, _)| (sigs.impls[*index].file.0, source.node));
        let mut closed = Closed {
            definitions: nodes
                .iter()
                .map(|(_, _, decl, assoc)| (&decl.application, assoc.name.as_str(), &assoc.value))
                .collect(),
            edges: vec![vec![]; nodes.len()],
            active: vec![false; nodes.len()],
            finished: vec![false; nodes.len()],
            values: vec![None; nodes.len()],
        };
        for i in 0..nodes.len() {
            closed.definition(i);
        }
        let edges = closed.edges;
        let groups = components(&edges);
        if groups.is_empty() {
            continue;
        } // Generic/class-only provenance is not represented yet.
        rejected.extend(program.generics.traits.iter().filter_map(|t| {
            t.name
                .strip_prefix("source trait ")
                .and_then(|n| n.parse::<u32>().ok())
                .map(ItemId)
        }));
        let label = |i: usize| {
            let (index, source, _, _) = nodes[i];
            let implementation = &sigs.impls[index];
            let node = reader.tree(implementation.file).node(implementation.node);
            let paths = node
                .children()
                .filter(|n| is_type_node(n.kind()))
                .collect::<Vec<_>>();
            format!(
                "<{} as {}>::{}",
                paths[1].text(reader.text(implementation.file)),
                paths[0].text(reader.text(implementation.file)),
                source.name
            )
        };
        let location = |i: usize| {
            let (index, source, _, _) = nodes[i];
            let file = sigs.impls[index].file;
            let declaration = reader.tree(file).node(source.node);
            (
                file,
                declaration
                    .children()
                    .find(|n| is_type_node(n.kind()))
                    .unwrap_or(declaration)
                    .span(),
            )
        };
        for group in groups {
            let path = cycle_path(&edges, &group);
            let Some(&first) = path.first() else {
                continue;
            };
            let (file, at) = location(first);
            let mut diagnostic = proverb_syntax::Diagnostic::new(crate::codes::UNFOUNDED_QUERY,
                format!("the associated type `{}` depends on itself", label(first)), at,
                "this definition returns to the same associated type")
                .note(format!("dependency path: {}", path.iter().map(|i| label(*i)).collect::<Vec<_>>().join(" -> ")))
                .help("change one of these definitions so that resolving it does not return to the same associated type");
            let mut explained = HashSet::new();
            for &i in &path {
                for &dependency in &edges[i] {
                    if !group.contains(&dependency) && explained.insert(dependency) {
                        let (other, span) = location(dependency);
                        let source = &reader.text(other)[span.start as usize..span.end as usize];
                        diagnostic = diagnostic.note(format!(
                            "normalization also uses `{}`, defined as `{source}`",
                            label(dependency)
                        ));
                    }
                }
            }
            for edge in path.windows(2) {
                let (other, span) = location(edge[0]);
                let message = format!("`{}` requires `{}`", label(edge[0]), label(edge[1]));
                if other == file {
                    if edge[0] != first {
                        diagnostic = diagnostic.also(span, message);
                    }
                } else {
                    let source = reader.resolved.world.file(other);
                    let line = proverb_syntax::Source::new(&source.path, &source.text)
                        .line_col(span.start)
                        .0;
                    diagnostic = diagnostic.note(format!("{message} at {}:{line}", source.path));
                }
            }
            errors.push((file, diagnostic));
        }
    }
    (errors, rejected)
}
