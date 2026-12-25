//! Declaration identities for concrete short associated paths. Candidate
//! selection never inspects the desired output or implementation bounds.
use crate::items::{Reader, is_type_node, last_segment};
use crate::ty::FastMap;
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::{Kind as K, Node};

#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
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
                let item = reader.resolved().world.item(id);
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
                let declaration = reader.node(item.file, item.node);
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
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct Head {
    file: FileId,
    interface: ItemId,
    represented: bool,
}
#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct HeadIndex {
    roots: FastMap<Root, Vec<Head>>,
    unknown: Vec<Head>,
}
impl HeadIndex {
    /// The implementations whose receiver is not known, each by its file
    /// and trait, and whether it is represented (`Dep::Derived(3)`).
    pub(crate) fn unknown(&self) -> impl Iterator<Item = (FileId, ItemId, bool)> + '_ {
        self.unknown
            .iter()
            .map(|head| (head.file, head.interface, head.represented))
    }
    /// Built once, before signature collection, so later declarations work and
    /// each source lookup need not rescan the package's syntax trees.
    pub fn new(reader: &Reader<'_>) -> Self {
        let mut out = Self::default();
        out.extend(reader, 0);
        out
    }
    /// The heads of the implementations in the files from `from` on, after
    /// those of the files before it: what `new` finds of every file.
    pub fn extend(&mut self, reader: &Reader<'_>, from: usize) {
        let out = self;
        for (i, _) in reader.resolved().world.files.iter().enumerate().skip(from) {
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
                let item = reader.resolved().world.item(tr);
                if item.kind != ItemKind::Interface {
                    continue;
                }
                let trait_decl = reader.node(item.file, item.node);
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
                                let item = reader.resolved().world.item(id);
                                reader
                                    .node(item.file, item.node)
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
        // The heads read are those of the receiver's implementations, and
        // those whose receiver is not known (RFC 0056).
        use crate::record::{Dep, record};
        match receiver {
            Root::Data(id) => record(Dep::ImplsOf(id)),
            Root::Primitive(_) => record(Dep::Whole),
        }
        record(Dep::Derived(3));
        let world = &reader.unrecorded().world;
        let here = world.file(file).module;
        let mut out = Vec::new();
        for head in self
            .roots
            .get(&receiver)
            .into_iter()
            .flatten()
            .chain(&self.unknown)
        {
            // the head's implementation is among `ImplsOf`, or in the
            // derived set of unknown receivers
            let item = reader.item(head.interface);
            if !world.visible(item, file) {
                continue;
            }
            let declaration = reader.node(item.file, item.node);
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
