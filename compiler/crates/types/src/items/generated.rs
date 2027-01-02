//! Generated declarations keep the source of their template for
//! diagnostics and a distinct name for each subject for replay.
//! Only packages with concrete outputs allocate these tables.

use super::*;
use crate::identity::{Identities, Identity};
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(crate) struct Origin {
    pub subject: ItemId,
    pub projects: bool,
    pub file: FileId,
    pub node: u32,
}

/// Only a splice in the length position of the method's array
/// result is a count operand. Its value is ordinary producer code.
pub(crate) fn result_count(method: Node<'_>) -> Option<Node<'_>> {
    let array = method.child(K::Ret)?.child(K::ArrayType)?;
    array
        .children()
        .filter(|c| !c.is_token())
        .nth(1)
        .filter(|n| n.kind() == K::Splice)
}

/// The syntax consumed at a reserved method site and the operand types
/// checked in its producer. An expression owns a whole checked block.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) enum MethodBody {
    /// Complete methods checked in the quotation's defining environment.
    Methods(usize),
    Members,
    Initializers {
        receiver: u32,
        implicit: bool,
    },
    Expression {
        parameters: Vec<(u32, Ty)>,
        block: u32,
        result: Ty,
        mode: Mode,
        places: Vec<Mode>,
    },
}

impl MethodBody {
    pub(crate) fn implicit(&self) -> Option<u32> {
        match self {
            Self::Initializers {
                receiver,
                implicit: true,
            } => Some(*receiver),
            _ => None,
        }
    }

    pub(crate) fn expression(&self) -> Option<u32> {
        match self {
            Self::Expression { block, .. } => Some(*block),
            _ => None,
        }
    }

    pub(crate) fn fixed_holes(&self) -> Option<usize> {
        match self {
            Self::Initializers {
                implicit: false, ..
            } => Some(2),
            Self::Initializers { .. } | Self::Members => Some(1),
            Self::Methods(holes) => Some(*holes),
            Self::Expression { .. } => None,
        }
    }
}

/// Source locations belong to this revision. Carry only the internal
/// constructor name, qualified by its function, through evaluation.
#[derive(Clone)]
pub(crate) struct ImplQuote {
    pub result_count: Option<u32>,
    pub producer: FnId,
    pub body: MethodBody,
    pub constructor: Arc<str>,
}

/// The same template can generate methods for many subjects. Use the
/// resolved method path (also available during a full source rebuild)
/// to recover the request from this revision, even for cached bodies.
#[derive(Clone, Default)]
pub struct DeriveSites(
    Option<Arc<FastMap<String, (FileId, u32)>>>,
    Option<Arc<Calls>>,
);

// Keep the shared resolution tables, not a walk of every caller's syntax.
// Resolve a macro alias only on the error path, in the current revision.
struct Calls {
    uses: Vec<proverb_resolve::Uses>,
    definitions: FastMap<ItemId, (FileId, u32)>,
}

impl DeriveSites {
    pub fn template(&self, file: u32, token: u32) -> Option<(FileId, u32)> {
        let calls = self.1.as_ref()?;
        let Def::Item(id) = calls.uses.get(file as usize)?.def(token)? else {
            return None;
        };
        calls.definitions.get(&id).copied()
    }

    pub fn request(&self, path: &str) -> Option<(FileId, u32)> {
        self.0.as_ref()?.get(path).copied()
    }
}

#[derive(Clone, Default)]
pub(crate) struct Generated {
    sites: DeriveSites,
    derive_sites: FastMap<ImplId, (FileId, u32)>,
    represented: proverb_syntax::hash::FastSet<(FileId, u32, ItemId)>,
    trait_bodies: FastMap<ItemId, (crate::replay::Revision, Vec<FnId>)>,
    functions: FastMap<FnId, Identity>,
    implementations: FastMap<ImplId, Identity>,
    fn_for: FastMap<Identity, FnId>,
    impl_for: FastMap<Identity, ImplId>,
    sources: FastMap<Identity, Origin>,
    method_bodies: FastMap<(FileId, u32), (MethodBody, FnId)>,
    requests: Vec<members::Request>,
    pub(crate) waiting: std::collections::BTreeMap<usize, Vec<FnSig>>,
    pub(crate) postponed: Vec<(FileId, Diagnostic)>,
    pub(crate) stages: FastMap<ImplId, usize>,
    composed: FastMap<ItemId, FastMap<String, proverb_resolve::records::Attached>>,
    pending_members: bool,
    /// A producer error prevented the batch from supplying any headers.
    pub(crate) producer_failed: bool,
    /// A failed use has no concrete bodies to check or cache.
    pub(super) rejected: proverb_syntax::hash::FastSet<ImplId>,
    // Only successful post-merge obligations of this particular output.
    pub(super) required: proverb_syntax::hash::FastSet<(ImplId, Ty, ItemId)>,
    selectors: FastMap<ImplId, FastMap<String, Binding>>,
    pub(crate) member_quotes: FastMap<(FileId, u32), Vec<members::Member>>,
    impl_quotes: FastMap<(FileId, u32), ImplQuote>,
    method_entries: FastMap<ImplId, FnId>,
    impl_sites: FastMap<(FnId, Arc<str>), u32>,
    observed: FastMap<ItemId, Observed>,
    paths: FastMap<(u32, u32), FastMap<String, Identity>>,
}

/// Only definition-side placement data belongs to the prefix. The guest
/// quotes themselves have already been compiled into the stored program.
/// Each consuming package checks and records its own concrete method entries.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct LibraryMethods {
    bodies: Vec<(FileId, u32, MethodBody, FnId)>,
    sites: Vec<(FnId, Arc<str>, u32)>,
}

impl LibraryMethods {
    pub(crate) fn of(g: Option<&Generated>) -> Self {
        let Some(g) = g else { return Self::default() };
        let mut bodies: Vec<_> = g
            .method_bodies
            .iter()
            .map(|(&(file, node), (body, owner))| (file, node, body.clone(), *owner))
            .collect();
        bodies.sort_unstable_by_key(|(file, node, ..)| (file.0, *node));
        let mut sites: Vec<_> = g
            .impl_sites
            .iter()
            .map(|((entry, name), &node)| (*entry, name.clone(), node))
            .collect();
        sites.sort_unstable_by(|(a, x, _), (b, y, _)| (a.0, x).cmp(&(b.0, y)));
        Self { bodies, sites }
    }

    pub(crate) fn restore(self, sigs: &mut Sigs) {
        for (file, node, body, owner) in self.bodies {
            sigs.record_method_body(file, node, body, owner);
        }
        for (entry, name, node) in self.sites {
            sigs.record_impl_site(entry, name, node);
        }
    }
}

/// Stable job names for downstream workers, including distinct declarations
/// produced at a single template location. A snapshot keeps the small
/// output index alive when the rest of the signature table is consumed.
pub struct ExportIdentities {
    source: Arc<Identities>,
    outputs: Option<Arc<Generated>>,
}

impl ExportIdentities {
    pub fn of(&self, tree: &proverb_typed::TypedDecl) -> Option<Identity> {
        if let Some(paths) = self
            .outputs
            .as_ref()
            .and_then(|o| o.paths.get(&(tree.file, tree.node.0)))
        {
            // Never fall back to the template's ID for a missing output.
            return paths.get(tree.path_of(tree.path)).copied();
        }
        self.source.of(FileId(tree.file), tree.node.0)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct FieldPlan<'a>(ItemId, &'a [(u32, usize)]);
impl FieldPlan<'_> {
    pub(crate) fn at(self, node: u32) -> Option<(ItemId, usize)> {
        self.1
            .iter()
            .find(|(at, _)| *at == node)
            .map(|&(_, i)| (self.0, i))
    }
}

#[derive(Clone)]
pub(super) struct Binding {
    pub selected: crate::typed_out::macro_code::SelectedMember,
    pub selectors: Vec<(u32, usize)>,
}

impl Sigs {
    /// An obligation of a concrete impl belongs to the derive use. Keep
    /// the template location too. In particular a checked prefix's
    /// diagnostics are filtered by file after the reporting passes.
    pub(crate) fn impl_diagnostic(
        &self,
        reader: &Reader<'_>,
        index: usize,
        (source, mut d): (FileId, Diagnostic),
    ) -> (FileId, Diagnostic) {
        let Some(&(file, at)) = self
            .generated
            .as_ref()
            .and_then(|g| g.derive_sites.get(&ImplId(index as u32)))
        else {
            return (source, d);
        };
        let origin = d.primary.span;
        d.primary.span = reader.node(file, at).span();
        let src = reader.resolved().world.file(source).source();
        d = d.related(&src, origin, "implementation generated from here");
        if source != file {
            for label in std::mem::take(&mut d.secondary) {
                d = d.related(&src, label.span, label.text);
            }
            // Source edits cannot be applied to the caller's file.
            for help in &mut d.help {
                help.edits.clear();
            }
        }
        (file, d)
    }

    pub(super) fn register_derived_bound(
        &mut self,
        file: FileId,
        at: u32,
        interface: ItemId,
        owner: ImplId,
    ) {
        let generated = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        generated.derive_sites.insert(owner, (file, at));
        generated.represented.insert((file, at, interface));
    }

    pub(crate) fn trait_bodies(&self, r: &Resolved, entry: ItemId) -> Option<&[FnId]> {
        let (key, methods) = self.generated.as_ref()?.trait_bodies.get(&entry)?;
        (*key == crate::replay::trait_template_header(r, entry)).then_some(methods)
    }

    pub(crate) fn has_generated_traits(&self) -> bool {
        self.generated
            .as_ref()
            .is_some_and(|g| !g.represented.is_empty())
    }

    pub(super) fn derived_bound(&self, file: FileId, at: u32, interface: ItemId) -> bool {
        self.generated
            .as_ref()
            .is_some_and(|g| g.represented.contains(&(file, at, interface)))
    }

    pub fn diagnostic_sites(&self, resolved: &proverb_resolve::Resolved) -> DeriveSites {
        let mut sites = self.derive_sites();
        let mut definitions = FastMap::default();
        for &i in self.macro_fns.iter().chain(self.library_templates.iter()) {
            // The library index already holds each template's source site.
            // Building diagnostic context must not decode its signature.
            let Some(site @ (file, node)) = self.fns.original_location(i) else {
                continue;
            };
            if let Some(id) = self.identities.item_at(file, node) {
                definitions.insert(id, site);
            }
        }
        if !definitions.is_empty() {
            sites.1 = Some(Arc::new(Calls {
                uses: resolved
                    .files
                    .iter()
                    .map(|file| file.uses.clone())
                    .collect(),
                definitions,
            }));
        }
        sites
    }

    pub fn derive_sites(&self) -> DeriveSites {
        self.generated
            .as_ref()
            .map(|g| g.sites.clone())
            .unwrap_or_default()
    }

    pub fn export_identities(&self) -> ExportIdentities {
        ExportIdentities {
            source: self.identities.clone(),
            outputs: self.generated.clone(),
        }
    }

    pub(super) fn tag_generated(
        &mut self,
        resolved: &Resolved,
        subject: ItemId,
        entry: ItemId,
        id: ImplId,
        projects: bool,
        request: (FileId, u32),
    ) -> Option<()> {
        let identities = &self.identities;
        let make = |file, node| {
            let mut key = blake3::Hasher::new();
            key.update(b"proverb:generated:1");
            key.update(&identities.item_identity(subject)?);
            key.update(&identities.item_identity(entry)?);
            key.update(&identities.of(file, node)?);
            Some(*key.finalize().as_bytes())
        };
        let imp = &self.impls[id.0 as usize];
        let key = make(imp.file, imp.node)?;
        let scope = if imp.interface.is_some() {
            crate::typed_out::generated_trait_path(resolved, subject, key)
        } else {
            crate::typed_out::impl_path(resolved, self, id)
        };
        let out = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        if imp.interface.is_some() {
            let (_, methods) = out.trait_bodies.entry(entry).or_insert_with(|| {
                (
                    crate::replay::trait_template_header(resolved, entry),
                    Vec::new(),
                )
            });
            methods.extend_from_slice(&imp.methods);
        }
        out.paths
            .entry((imp.file.0, imp.node))
            .or_default()
            .insert(scope.clone(), key);
        out.implementations.insert(id, key);
        if out.impl_for.insert(key, id).is_some() {
            return None;
        }
        out.sources.insert(
            key,
            Origin {
                subject,
                projects,
                file: imp.file,
                node: imp.node,
            },
        );
        if projects && let Some(inputs) = Observed::read(resolved, subject, entry, id) {
            out.observed.insert(subject, inputs);
        }
        for &fid in &imp.methods {
            let f = &self.fns[fid.0 as usize];
            let mut key = make(f.file, f.node)?;
            if let Some(methods) = out.selectors.get(&id) {
                // A helper can change an operand without touching the
                // quoted body. Track type operands too. Preserve job
                // addresses when the same named fields merely move.
                let mut hash = blake3::Hasher::new();
                hash.update(&key);
                hash.update(f.name.as_bytes());
                let adt = self.adts.unrecorded().get(&subject)?;
                for &i in &methods.get(&f.name)?.selected.fields {
                    hash.update(&[0]);
                    hash.update(adt.fields.get(i as usize)?.name.as_bytes());
                }
                key = *hash.finalize().as_bytes();
            }
            let path = format!("{scope}::{}", f.name);
            Arc::make_mut(out.sites.0.get_or_insert_with(Default::default))
                .insert(path.clone(), request);
            out.paths
                .entry((f.file.0, f.node))
                .or_default()
                .insert(path, key);
            out.functions.insert(fid, key);
            if out.fn_for.insert(key, fid).is_some() {
                return None;
            }
            out.sources.insert(
                key,
                Origin {
                    subject,
                    projects,
                    file: f.file,
                    node: f.node,
                },
            );
        }
        // Elaboration can fail on the implementation header itself.
        Arc::make_mut(out.sites.0.get_or_insert_with(Default::default)).insert(scope, request);
        Some(())
    }

    /// Decide which package checks and publishes a concrete implementation.
    /// Keep the template file on each declaration for resolution and errors.
    pub(crate) fn publication_file(
        &self,
        world: &proverb_resolve::World,
        owner: Option<ImplId>,
        source: FileId,
    ) -> FileId {
        owner
            .and_then(|id| self.generated_impl(id))
            .and_then(|key| self.generated_source(&key))
            .map_or(source, |origin| world.attributed(origin.subject).0)
    }

    pub(crate) fn required_evidence(&self, caller: &FnSig, id: ImplId) -> bool {
        let Some(owner) = caller.owner else {
            return false;
        };
        let implementation = &self.impls.unrecorded()[id.0 as usize];
        let Some((Def::Item(interface), _)) = implementation.interface.as_ref() else {
            return false;
        };
        self.generated.as_ref().is_some_and(|g| {
            g.required
                .contains(&(owner, implementation.self_ty, *interface))
        })
    }

    pub(crate) fn generated_fn(&self, id: FnId) -> Option<Identity> {
        self.generated.as_ref()?.functions.get(&id).copied()
    }

    pub(crate) fn generated_impl(&self, id: ImplId) -> Option<Identity> {
        self.generated.as_ref()?.implementations.get(&id).copied()
    }

    pub(crate) fn generated_source(&self, key: &Identity) -> Option<Origin> {
        self.generated.as_ref()?.sources.get(key).copied()
    }

    pub(crate) fn generated_function_at(&self, key: &Identity) -> Option<FnId> {
        self.generated.as_ref()?.fn_for.get(key).copied()
    }

    pub(crate) fn generated_impl_at(&self, key: &Identity) -> Option<ImplId> {
        self.generated.as_ref()?.impl_for.get(key).copied()
    }

    pub(crate) fn projected_field(&self, f: &FnSig) -> Option<FieldPlan<'_>> {
        let table = self.generated.as_ref()?;
        let id = f.owner?;
        let receiver = table.sources.get(table.implementations.get(&id)?)?.subject;
        let binding = table.selectors.get(&id)?.get(&f.name)?;
        Some(FieldPlan(receiver, &binding.selectors))
    }

    pub(crate) fn unpublished_trait(&self, subject: ItemId, interface: ItemId) -> bool {
        self.generated.as_ref().is_some_and(|g| {
            g.pending_members
                && (g.producer_failed || self.diags.iter().any(|(_, d)| !d.is_warning()))
                && g.requests.iter().any(|r| {
                    let Some(members::Output::Trait {
                        interface: requested,
                        ..
                    }) = &r.output
                    else {
                        return false;
                    };
                    r.subject == subject && *requested == interface
                })
        })
    }

    pub(crate) fn incomplete_members(&self, subject: ItemId) -> bool {
        self.generated
            .as_ref()
            .is_some_and(|g| g.pending_members && g.requests.iter().any(|r| r.subject == subject))
    }

    pub(super) fn bind_output(
        &mut self,
        id: ItemId,
        path: String,
        output: proverb_resolve::records::Attached,
    ) -> bool {
        Arc::make_mut(self.generated.get_or_insert_with(Default::default))
            .composed
            .entry(id)
            .or_default()
            .insert(path, output)
            .is_none()
    }

    pub(crate) fn composed_output(
        &self,
        id: ItemId,
        path: &str,
    ) -> Option<&proverb_resolve::records::Attached> {
        self.generated.as_ref()?.composed.get(&id)?.get(path)
    }

    pub(super) fn members_ready(&mut self) {
        Arc::make_mut(self.generated.as_mut().unwrap()).pending_members = false;
    }

    pub(super) fn defer_members(&mut self, request: members::Request) {
        let g = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        g.pending_members = true;
        g.requests.push(request);
    }
    pub(crate) fn member_requests(&self) -> &[members::Request] {
        self.generated.as_ref().map_or(&[], |g| &g.requests)
    }
    // The closed library prefix cannot call into client code. Neither
    // initial publication nor sparse edits need client bodies for it.
    pub(crate) fn has_local_producer(&self) -> bool {
        self.member_requests()
            .iter()
            .any(|request| request.origin.0 >= self.done_files)
    }
    pub(super) fn bind_selectors(&mut self, owner: ImplId, bindings: FastMap<String, Binding>) {
        Arc::make_mut(self.generated.as_mut().unwrap())
            .selectors
            .insert(owner, bindings);
    }
    pub(super) fn member_sites(&self) -> impl Iterator<Item = &members::Member> {
        self.generated
            .iter()
            .flat_map(|g| g.member_quotes.values())
            .flatten()
            .flat_map(members::Member::sites)
    }
    pub(crate) fn record_members(
        &mut self,
        file: FileId,
        quote: u32,
        members: Vec<members::Member>,
    ) {
        let g = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        g.member_quotes.insert((file, quote), members);
    }

    pub(crate) fn member_quote(&self, file: FileId, quote: u32) -> Option<&[members::Member]> {
        self.generated
            .as_ref()?
            .member_quotes
            .get(&(file, quote))
            .map(Vec::as_slice)
    }

    pub(super) fn record_method_body(
        &mut self,
        file: FileId,
        literal: u32,
        body: MethodBody,
        producer: FnId,
    ) {
        let g = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        g.method_bodies.insert((file, literal), (body, producer));
    }

    pub(super) fn record_impl_quote(
        &mut self,
        file: FileId,
        quote: Node<'_>,
        producer: FnId,
        body: MethodBody,
        constructor: Arc<str>,
    ) {
        let result_count = body.expression().and_then(|_| {
            let member = quote
                .child(K::ImplItem)?
                .child(K::ItemList)?
                .child(K::FnItem)?;
            Some(result_count(member)?.index())
        });
        let g = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        g.impl_quotes.insert(
            (file, quote.index()),
            ImplQuote {
                result_count,
                producer,
                body,
                constructor,
            },
        );
    }

    pub(crate) fn impl_quote(&self, file: FileId, quote: u32) -> Option<&ImplQuote> {
        self.generated.as_ref()?.impl_quotes.get(&(file, quote))
    }

    pub(crate) fn impl_site(&self, producer: FnId, constructor: &Arc<str>) -> Option<u32> {
        self.generated
            .as_ref()?
            .impl_sites
            .get(&(producer, constructor.clone()))
            .copied()
    }

    pub(super) fn record_impl_site(&mut self, entry: FnId, constructor: Arc<str>, literal: u32) {
        let g = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        g.impl_sites.insert((entry, constructor), literal);
    }

    pub(super) fn record_method_entry(&mut self, owner: ImplId, entry: FnId) {
        let g = Arc::make_mut(self.generated.get_or_insert_with(Default::default));
        g.method_entries.insert(owner, entry);
    }

    /// An abstract check follows the quote's lexical owner. A concrete
    /// placement runs the entry that requested the method, even if several
    /// entries share a helper or its output has the same literal site.
    pub(crate) fn method_body(
        &self,
        file: FileId,
        literal: u32,
        owner: Option<ImplId>,
    ) -> Option<(&MethodBody, FnId)> {
        let g = self.generated.as_ref()?;
        let (body, definition) = g.method_bodies.get(&(file, literal))?;
        let producer = match owner {
            Some(id) => *g.method_entries.get(&id)?,
            None => *definition,
        };
        Some((body, producer))
    }

    /// A reserved method depends on the producer that supplies its body.
    /// This edge has no runtime call site to serialize. Resolve the current
    /// owner both on first check and when replaying a portable body.
    pub(crate) fn method_dependency(&self, f: &FnSig, block: Node<'_>) -> Option<(u32, FnId)> {
        let (body, producer) = self.method_body(f.file, block.index(), f.owner)?;
        body.expression()?;
        Some((block.index(), producer))
    }

    pub(crate) fn rejected_method(&self, owner: Option<ImplId>) -> bool {
        owner.is_some_and(|id| {
            self.generated
                .as_ref()
                .is_some_and(|g| g.rejected.contains(&id))
        })
    }

    pub(crate) fn generated_subject(&self, id: Option<ImplId>) -> Option<ItemId> {
        self.generated_source(&self.generated_impl(id?)?)
            .filter(|source| !source.projects)
            .map(|source| source.subject)
    }
}

// Reuse a placement only when running the same guest on the new
// field order yields equivalent members and operands by name.
// Restrict the observation to named fields with resolved primitive types
// and a single derive. Other shapes use the full declaration pass.
#[derive(Clone)]
struct Observed {
    of: ImplId,
    entry: ItemId,
    header: String,
    types: Vec<u16>,
}

impl Observed {
    fn read(r: &Resolved, subject: ItemId, entry: ItemId, of: ImplId) -> Option<Self> {
        let (id, at) = r.world.attributed(subject);
        let file = r.world.file(id);
        let decl = file.parsed.tree.node(at);
        if decl.kind() != K::StructItem
            || decl
                .children()
                .any(|n| !n.is_token() && !matches!(n.kind(), K::Vis | K::Bounds | K::FieldList))
        {
            return None;
        }
        let mut bounds = decl
            .child(K::Bounds)?
            .children()
            .filter(|c| c.kind() == K::Bound);
        let bound = bounds.next()?;
        let name = last_segment(bound.child(K::PathType)?)?;
        let uses = &r.files[id.0 as usize].uses;
        if bounds.next().is_some() || uses.def(name.index()) != Some(Def::Item(entry)) {
            return None;
        }
        let fields = decl.child(K::FieldList)?;
        let mut types = Vec::new();
        for field in fields.children().filter(|n| !n.is_token()) {
            if field.kind() != K::Field
                || field
                    .children()
                    .any(|n| !n.is_token() && n.kind() != K::PathType)
            {
                return None;
            }
            let name = field.child(K::PathType)?.only_child()?.only_child()?;
            let Def::Builtin(i) = uses.def(name.index())? else {
                return None;
            };
            if BUILTIN[i as usize].1 != "prim" {
                return None;
            }
            types.push(i);
        }
        let header = file
            .text
            .part(decl.span().start as usize..fields.span().start as usize)?
            .into_owned();
        Some(Self {
            of,
            entry,
            header,
            types,
        })
    }
}

impl Sigs {
    pub(crate) fn permute_projectors(
        &mut self,
        r: &Resolved,
        subject: ItemId,
        templates: &crate::templates::Templates,
        counts: &crate::templates::Counts,
    ) -> Option<ImplId> {
        let entry = self.generated.as_ref()?.observed.get(&subject)?.entry;
        let path = crate::typed_out::fn_path(r, self, self.fn_of_item[&entry]);
        let old = self.generated.as_ref()?.observed.get(&subject)?;
        let new = Observed::read(r, subject, old.entry, old.of)?;
        let adt = self.adts.unrecorded().get(&subject)?;
        if old.header != new.header
            || old.types.len() != new.types.len()
            || adt.fields.len() != old.types.len()
        {
            return None;
        }
        let mut prior: FastMap<_, _> = adt
            .fields
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect();
        let (file, at) = r.world.attributed(subject);
        let source = r.world.file(file);
        let fields = source.parsed.tree.node(at).child(K::FieldList)?;
        let mut next = adt.clone();
        let mut previous_indices = Vec::with_capacity(old.types.len());
        let mut now = vec![0; old.types.len()];
        for (i, f) in fields
            .children()
            .filter(|n| n.kind() == K::Field)
            .enumerate()
        {
            let previous = prior.remove(f.child(K::Ident)?.text(&source.text))?;
            if old.types[previous] != new.types[i] {
                return None;
            }
            next.fields[i] = adt.fields[previous].clone();
            previous_indices.push(previous as u32);
            now[previous] = i;
        }
        if !prior.is_empty() {
            return None;
        }
        let output = templates
            .implementation(r, self, &path, &next, counts)
            .ok()?;
        let generated = Arc::make_mut(self.generated.as_mut()?);
        let old = generated.observed.get_mut(&subject)?;
        let imp = &mut self.impls[old.of.0 as usize];
        let crate::typed_out::macro_code::EvaluatedBody::Members(items) = &output.body else {
            return None;
        };
        let mut by_name: FastMap<_, _> = imp
            .methods
            .iter()
            .map(|&id| (self.fns.name(id.0 as usize), id))
            .collect();
        let bindings = generated.selectors.get_mut(&old.of)?;
        let mut methods = Vec::with_capacity(items.len());
        for item in items {
            let name = item.name.as_ref();
            let before = &bindings.get(name)?.selected;
            if before.site != item.site
                || before.fields.len() != item.fields.len()
                || item
                    .fields
                    .iter()
                    .zip(&before.fields)
                    .any(|(&new, old)| previous_indices.get(new as usize) != Some(old))
            {
                return None;
            }
            methods.push(by_name.remove(name)?);
        }
        if !by_name.is_empty() {
            return None;
        }
        for binding in bindings.values_mut() {
            for (_, i) in &mut binding.selectors {
                *i = *now.get(*i)?;
            }
            for i in &mut binding.selected.fields {
                *i = *now.get(*i as usize)? as u32;
            }
        }
        imp.methods = methods;
        *old = new;
        Some(old.of)
    }
}
