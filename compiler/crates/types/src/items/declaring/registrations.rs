//! A trait author may register exactly one deriving macro (`macro.derive`).
//! Resolve both sides by declaration identity. No caller needs the name
//! or visibility of the registered macro.

use super::*;

pub(super) fn item(
    reader: &Reader<'_>,
    file: FileId,
    path: Node<'_>,
    kind: ItemKind,
) -> Option<ItemId> {
    if path.kind() != K::PathType || last_args(path).is_some() || path.child(K::ValueArgs).is_some()
    {
        return None;
    }
    let Def::Item(id) = reader.def(file, last_segment(path)?.index())? else {
        return None;
    };
    (reader.item(id).kind == kind).then_some(id)
}

pub(super) fn collect(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    results: &FastMap<ItemId, ItemId>,
) -> FastMap<ItemId, ItemId> {
    let world = &reader.unrecorded().world;
    let package = |file| world.module(world.file(file).module).package;
    let mut entries = FastMap::default();
    for i in sigs.done_files as usize..world.files.len() {
        let file = FileId(i as u32);
        let root = reader.tree(file).root();
        for d in root.children().filter(|c| c.kind() == K::DeriveItem) {
            let mut paths = d.children().filter(|c| c.kind() == K::PathType);
            let (Some(tr), Some(m)) = (paths.next(), paths.next()) else {
                continue;
            };
            let (Some(t), Some(maker)) = (
                item(reader, file, tr, ItemKind::Interface),
                item(reader, file, m, ItemKind::Macro),
            ) else {
                continue;
            };
            let name = &reader.item(t).name;
            if package(reader.item(t).file) != package(file) {
                reject(
                    sigs,
                    file,
                    tr,
                    &format!("only the package of `{name}` may register its derive macro"),
                    "this trait belongs to a different package",
                );
            } else if results.get(&maker) != Some(&t) {
                reject(
                    sigs,
                    file,
                    m,
                    &format!(
                        "`{}` does not give `Impl<S: {name}>`",
                        reader.item(maker).name
                    ),
                    "the result must implement this trait",
                );
            } else if entries.insert(t, maker).is_some() {
                reject(
                    sigs,
                    file,
                    d,
                    &format!("`{name}` already has a derive macro"),
                    "a trait has only one derive macro",
                );
            }
        }
    }
    entries
}

/// Reject an incomplete or mismatched fixed template even without uses.
/// Both signatures use parameter 0 for Self. Concrete outputs go through
/// the ordinary implementation and coherence checks after placement.
pub(super) fn conforms(
    reader: &Reader<'_>,
    sigs: &Sigs,
    interface: ItemId,
    methods: &[FnSig],
) -> bool {
    let Some(t) = sigs.traits.get(&interface) else {
        return false;
    };
    if !t.associated.is_empty() || !t.generics.is_empty() || !t.equalities.is_empty() {
        return false;
    }
    // Consume each declared slot at most once. A template can omit a
    // provided method, but cannot add an unknown method in its place.
    let mut remaining = t
        .methods
        .iter()
        .map(|id| &sigs.fns[id.0 as usize])
        .filter(|m| m.restated_by.is_none())
        .collect::<Vec<_>>();
    for own in methods {
        let Some(i) = remaining.iter().position(|m| m.name == own.name) else {
            return false;
        };
        let declared = remaining.swap_remove(i);
        let decl = reader.node(declared.file, declared.node);
        let member = reader.node(own.file, own.node);
        // template_matches checks the logical mode against the trait slot,
        // just as it does for a handwritten implementation.
        if declared.erase
            || declared.generics.len() != 1
            || decl.child(K::WhereClause).is_some()
            || member.child(K::WhereClause).is_some()
            || decl.child(K::Needs).is_some()
            || declared.written_receiver.is_some()
            || declared
                .params
                .iter()
                .zip(&own.params)
                .any(|(expected, actual)| {
                    expected.proof_type.is_some() != actual.proof_type.is_some()
                })
            || contract_entries(decl, K::Gives).count()
                != contract_entries(member, K::Gives).count()
            || !crate::members::template_matches(
                reader,
                sigs,
                &reader.item(interface).name,
                own,
                declared,
            )
        {
            return false;
        }
    }
    remaining
        .into_iter()
        .all(|m| !crate::members::required_method(reader, m))
}

pub(super) fn signatures(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    imp: Node<'_>,
    interface: ItemId,
    generics: &[Generic],
) -> Vec<FnSig> {
    let receiver = sigs.interner.mk(Kind::Param(0));
    imp.child(K::ItemList)
        .into_iter()
        .flat_map(|list| list.children())
        .filter(|n| n.kind() == K::FnItem)
        .map(|member| {
            let mut method = function_signature(
                reader,
                sigs,
                aliases,
                file,
                member,
                generics,
                Some(receiver),
                None,
                Some(TraitApplication {
                    interface,
                    receiver,
                    arguments: vec![],
                }),
                None,
            );
            // At this stage Self is abstract. Use only the prerequisites
            // every concrete impl must discharge, never the impl itself.
            // For a non-generic trait, Self is parameter zero in both scopes.
            if let Some(tr) = sigs.traits.get(&interface)
                && tr.generics.is_empty()
            {
                method.bounds.extend_from_slice(&tr.bounds);
            }
            method
        })
        .collect()
}

impl Sigs {
    /// Changing just a fixed template body leaves the ordinary trait
    /// index intact. Validate it at abstract Self again before scheduling
    /// each placed method. Rebuild the whole declaring closure on changed
    /// helper edges, an unused template or a changed implementation header.
    pub(crate) fn refresh_trait_bodies(
        &mut self,
        r: &Resolved,
        changed: &[(FileId, u32)],
        dirty: &mut Vec<crate::Job>,
    ) -> Option<()> {
        let reader = Reader::new(r);
        for &(file, at) in changed {
            let entry = self.identities.item_at(file, at)?;
            // Only a fixed template has no executable job. A computed
            // producer can change the selection even with the same header.
            if self.fn_of_item.contains_key(&entry)
                || producer(&reader, file, reader.node(file, at))
            {
                return None;
            }
            let methods = self.trait_bodies(r, entry)?;
            dirty.extend(methods.iter().map(|id| crate::Job::Function(id.0 as usize)));
            let (imp, Template::Trait(interface, generics), _) =
                template(&reader, file, reader.node(file, at), || None)?
            else {
                return None;
            };
            let aliases = std::mem::take(&mut self.aliases);
            let functions = signatures(&reader, self, &aliases, file, imp, interface, &generics);
            self.aliases = aliases;
            if !self.diags.is_empty() || !conforms(&reader, self, interface, &functions) {
                return None;
            }
            let foreign = crate::foreign::Values::new(crate::Reader::new(r), self);
            let mut cx = crate::body_context(Reader::new(r), self, &foreign, true);
            cx.module_template = true;
            for f in &functions {
                let result = crate::check::check_body(&cx, f);
                if !result.diags.is_empty() || result.generated_read.is_some() {
                    return None;
                }
                // Comparing only the package union would miss the removal
                // of a shared edge and leave a later edit with stale roots.
                let old = self
                    .closed_functions
                    .as_ref()
                    .and_then(|table| table.roots.get(&(f.file, f.node)))
                    .map_or(&[][..], |roots| roots.as_ref());
                if helper_roots(r, self, f.file, &result.callees, &result.dispatch) != old {
                    return None;
                }
            }
        }
        Some(())
    }
}
