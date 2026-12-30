//! Declaration identities for concrete short associated paths. Candidate
//! selection never inspects the desired output or implementation bounds.
use crate::items::{Reader, is_type_node, last_segment};
use crate::ty::{FastMap, Kind};
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::{Kind as K, Node, hash::FastSet};

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Root {
    Data(ItemId),
    Primitive(u16),
}

/// The primitive type that a type of the program is.
pub(crate) fn primitive(kind: Kind) -> Option<Root> {
    let name = match kind {
        Kind::Int(i) => i.name(),
        Kind::Bool => "bool",
        Kind::Char => "char",
        Kind::Str => "str",
        Kind::Float(32) => "f32",
        Kind::Float(64) => "f64",
        _ => return None,
    };
    let named = |(n, class, _): &(&str, &str, _)| *n == name && *class == "prim";
    let at = proverb_resolve::names::BUILTIN.iter().position(named)?;
    Some(Root::Primitive(at as u16))
}

/// The primitive type at `i` among the built-in names.
pub(crate) fn primitive_kind(i: u16) -> Kind {
    match proverb_resolve::names::BUILTIN[i as usize].0 {
        "bool" => Kind::Bool,
        "char" => Kind::Char,
        "str" => Kind::Str,
        "f32" => Kind::Float(32),
        "f64" => Kind::Float(64),
        name => crate::ty::IntTy::from_name(name).map_or(Kind::Unknown, Kind::Int),
    }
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
                let item = reader.item(id);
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
pub(crate) fn plain_path(n: Node<'_>) -> bool {
    n.kind() == K::PathType
        && n.child(K::ValueArgs).is_none()
        && !n.children().any(|s| {
            s.kind() == K::PathSeg
                && (s.child(K::GenericArgs).is_some() || s.child(K::ValueArgs).is_some())
        })
}
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct Head {
    file: FileId,
    node: u32,
    interface: ItemId,
    represented: bool,
}
impl Head {
    /// The head of an implementation of a trait, and its receiver, if that
    /// could be a nominal or primitive type.
    fn of(
        reader: &Reader<'_>,
        file: FileId,
        declaration: Node<'_>,
    ) -> Option<(Option<Root>, Self)> {
        declaration.child(K::For)?;
        let mut paths = declaration.children().filter(|n| is_type_node(n.kind()));
        let (interface, receiver) = (paths.next()?, paths.next()?);
        let Some(Def::Item(tr)) = last_segment(interface).and_then(|n| reader.def(file, n.index()))
        else {
            return None;
        };
        let item = reader.resolved().world.item(tr);
        if item.kind != ItemKind::Interface {
            return None;
        }
        let trait_decl = reader.node(item.file, item.node);
        let root = last_segment(receiver)
            .and_then(|n| reader.def(file, n.index()))
            .and_then(|d| root(reader, d));
        if root.is_none() && receiver.kind() != K::PathType {
            // A tuple/array head cannot match a nominal or primitive receiver.
            return None;
        }
        let head = Head {
            file,
            node: declaration.index(),
            interface: tr,
            represented: declaration.child(K::Generics).is_none()
                && declaration.child(K::WhereClause).is_none()
                && trait_decl.child(K::Generics).is_none()
                && plain_path(interface)
                && plain_path(receiver)
                && root.is_some_and(|r| match r {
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
        Some((root, head))
    }
}

/// The type that an implementation is of, as it is written: last, after a
/// trait's name.
pub fn implemented(imp: Node<'_>) -> Option<Node<'_>> {
    imp.children().filter(|c| is_type_node(c.kind())).last()
}

/// The implementation that `n` stands in. The search goes down from the whole
/// file, so that it passes over each declaration before `n` in one step.
pub(crate) fn around(n: Node<'_>) -> Option<Node<'_>> {
    let mut outer = n.file();
    let mut found = None;
    while outer.dense() < n.dense() {
        if outer.kind() == K::ImplItem {
            found = Some(outer);
        }
        let before = outer.children().take_while(|c| c.dense() <= n.dense());
        outer = before.last()?;
    }
    found
}

/// The type that the path `Type::NAME` of `file` names a member of. `Self` is
/// the type of the implementation that the path stands in.
pub(crate) fn qualifier(reader: &Reader<'_>, file: FileId, path: Node<'_>) -> Option<Root> {
    qualifier_within(reader, None, file, path)
}

/// [`qualifier`], where `Self` is the type of the implementation `within`, if
/// that is given: what a trait declares is read for each one.
pub(crate) fn qualifier_within(
    reader: &Reader<'_>,
    within: Option<(FileId, u32)>,
    file: FileId,
    path: Node<'_>,
) -> Option<Root> {
    let segments = path.children().filter(|c| c.kind() == K::PathSeg);
    let [.., of, _] = segments.collect::<Vec<_>>()[..] else {
        return None;
    };
    let named = (of.children()).find(|c| matches!(c.kind(), K::Ident | K::SelfUpper))?;
    let def = match reader.def(file, named.index())? {
        Def::SelfType => {
            let (file, imp) = match within {
                Some(at) => at,
                None => (file, around(path)?.index()),
            };
            let of = implemented(reader.node(file, imp))?;
            reader.def(file, last_segment(of)?.index())?
        }
        def => def,
    };
    root(reader, def)
}

/// The type whose constants the declaration `imp` has: an implementation
/// without a trait (`items.impl.const`). Only std has one of a primitive
/// type.
fn constants_of(reader: &Reader<'_>, file: FileId, imp: Node<'_>) -> Option<Root> {
    if imp.child(K::For).is_some()
        || !imp
            .child(K::ItemList)?
            .children()
            .any(|c| c.kind() == K::ConstItem)
    {
        return None;
    }
    let world = &reader.unrecorded().world;
    let named = last_segment(implemented(imp)?)?;
    root(reader, reader.def(file, named.index())?)
        .filter(|r| matches!(r, Root::Data(_)) || world.in_std(world.file(file).module))
}

/// A constant that an implementation declares, or that it leaves to the
/// default of its trait.
pub(crate) struct Constant<'r> {
    pub of: Root,
    /// where the implementation is
    pub within: FileId,
    pub owner: Node<'r>,
    /// where the constant is declared, in the implementation or the trait
    pub file: FileId,
    pub decl: Node<'r>,
    /// the trait that declares it
    pub interface: Option<ItemId>,
}

impl Constant<'_> {
    /// Whether `path`, which names it, names no type argument, also not by
    /// a parameter of an implementation: whether the type has it is then
    /// clear from the name alone.
    pub fn of_plain_type(&self, file: FileId, path: Node<'_>) -> bool {
        let own = || {
            around(path).is_some_and(|imp| (file, imp.index()) == (self.within, self.owner.index()))
        };
        let has = |kind| path.subtree().any(|n| n.kind() == kind);
        self.owner.child(K::Generics).is_none()
            && !has(K::GenericArgs)
            && (!has(K::SelfUpper) || own() || implemented(self.owner).is_some_and(plain_path))
    }
}

#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
pub(crate) struct HeadIndex {
    roots: FastMap<Root, Vec<Head>>,
    unknown: Vec<Head>,
    /// The implementations that declare constants of a type, by where they
    /// are.
    constants: FastMap<Root, Vec<(FileId, u32)>>,
    /// The receivers that some signature asked for ([`HeadIndex::asked`]).
    #[serde(skip)]
    asked: std::sync::Arc<std::sync::Mutex<FastSet<Root>>>,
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
        self.asked = Default::default();
        for (i, _) in reader.resolved().world.files.iter().enumerate().skip(from) {
            let file = FileId(i as u32);
            for declaration in reader.tree(file).all().filter(|n| n.kind() == K::ImplItem) {
                if let Some(root) = constants_of(reader, file, declaration) {
                    let at = (file, declaration.index());
                    self.constants.entry(root).or_default().push(at);
                }
                match Head::of(reader, file, declaration) {
                    Some((Some(root), head)) => self.roots.entry(root).or_default().push(head),
                    Some((None, head)) => self.unknown.push(head),
                    None => {}
                }
            }
        }
    }
    /// Note that a signature asked for the implementations of a receiver.
    /// A session collects it again only when a declaration that it names
    /// is another one.
    pub fn ask(&self, receiver: Root) {
        self.asked.lock().unwrap().insert(receiver);
    }
    fn asked(&self, receiver: &Root) -> bool {
        self.asked.lock().unwrap().contains(receiver)
    }
    /// Take in one more implementation. None if a signature could read
    /// another answer then.
    pub fn insert(
        &mut self,
        reader: &Reader<'_>,
        file: FileId,
        declaration: Node<'_>,
    ) -> Option<()> {
        if let Some(root) = constants_of(reader, file, declaration) {
            if self.asked(&root) {
                return None;
            }
            let places = self.constants.entry(root).or_default();
            let at = (file, declaration.index());
            places.insert(places.partition_point(|other| *other < at), at);
        }
        match Head::of(reader, file, declaration) {
            Some((None, _)) => return None,
            Some((Some(root), _)) if self.asked(&root) => return None,
            Some((Some(root), head)) => {
                let heads = self.roots.entry(root).or_default();
                let at = |head: &Head| (head.file.0, head.node);
                let after = heads.partition_point(|other| at(other) < at(&head));
                heads.insert(after, head);
            }
            None => {}
        }
        Some(())
    }
    /// Forget the implementation of a trait that was at a place, for a
    /// receiver as its signature has it. None as for [`HeadIndex::insert`].
    pub fn remove(&mut self, receiver: Option<Root>, file: FileId, node: u32) -> Option<()> {
        let is = |head: &Head| (head.file, head.node) == (file, node);
        if self.unknown.iter().any(is) {
            return None;
        }
        if let Some(root) = receiver
            && let Some(places) = self.constants.get_mut(&root)
            && let Some(i) = places.iter().position(|at| *at == (file, node))
        {
            places.remove(i);
            return (!self.asked(&root)).then_some(());
        }
        if let Some(root) = receiver
            && let Some(heads) = self.roots.get_mut(&root)
            && let Some(i) = heads.iter().position(is)
        {
            heads.remove(i);
            return (!self.asked(&root)).then_some(());
        }
        Some(())
    }
    /// The constant of `of` that the path `Type::NAME` of `file` names, as in
    /// `usize::MAX`, if an implementation without a trait declares it. A
    /// type has one of the name, whatever its arguments (`mod.method.clash`).
    /// `signature` says that a signature reads it ([`HeadIndex::ask`]).
    pub fn constant<'r>(
        &self,
        reader: &Reader<'r>,
        of: Root,
        (file, path): (FileId, Node<'_>),
        signature: bool,
    ) -> Option<Constant<'r>> {
        use crate::record::{Dep, record};
        if signature {
            self.ask(of);
        }
        let name = last_segment(path)?.text(reader.text(file));
        let found = (self.constants.get(&of).into_iter().flatten()).find_map(|&(file, owner)| {
            let owner = reader.node(file, owner);
            let text = reader.text(file);
            let decl = owner.child(K::ItemList)?.children().find(|c| {
                c.kind() == K::ConstItem
                    && c.child(K::Ident).is_some_and(|own| own.text(text) == name)
            })?;
            Some(Constant {
                of,
                within: file,
                owner,
                file,
                decl,
                interface: None,
            })
        });
        // One that is found was read where it is declared, and another of
        // its name is an error of its own. A signature says so all the
        // same: one that a file's stored signatures hold was not asked for.
        if found.is_none() || signature {
            record(match of {
                Root::Data(id) => Dep::ImplsOf(id),
                Root::Primitive(_) => Dep::Std,
            });
        }
        found
    }
    /// The constants `name` that traits, or `only` that one, give the type `of`
    /// (`const.trait`), each None where the type or the trait has parameters.
    pub fn trait_constants<'r>(
        &self,
        reader: &Reader<'r>,
        of: Root,
        name: &str,
        only: Option<ItemId>,
    ) -> Vec<Option<Constant<'r>>> {
        use crate::record::{Dep, record};
        self.ask(of);
        record(match of {
            Root::Data(id) => Dep::ImplsOf(id),
            Root::Primitive(_) => Dep::Std,
        });
        let declared = |file: FileId, node: Node<'r>| {
            node.child(K::ItemList)?.children().find(|c| {
                c.kind() == K::ConstItem
                    && (c.child(K::Ident)).is_some_and(|own| own.text(reader.text(file)) == name)
            })
        };
        let heads = self.roots.get(&of).into_iter().flatten();
        let heads = heads.filter(|head| only.is_none_or(|only| head.interface == only));
        let found = heads.filter_map(|head| {
            let tr = reader.item(head.interface);
            let by_trait = declared(tr.file, reader.node(tr.file, tr.node))?;
            let owner = reader.node(head.file, head.node);
            let (file, decl) = match declared(head.file, owner) {
                Some(own) => (head.file, own),
                None => (tr.file, by_trait),
            };
            Some(head.represented.then_some(Constant {
                of,
                within: head.file,
                owner,
                file,
                decl,
                interface: Some(head.interface),
            }))
        });
        found.collect()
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
