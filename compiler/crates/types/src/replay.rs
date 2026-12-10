//! Revisions for local source artifacts. Resolution runs against the current
//! selected graph before replay, so changed and newly missing bindings are
//! observable even when the function's text is identical.

use crate::check::{Body, BodyCall, BodyLocal, FnResult, Lending};
use crate::identity::{Identities, Identity};
use crate::ty::{FastMap, Interner, Ty, Types, View, import_type};
use crate::{FnId, FnSig, ImplId, Mode, Sigs};
use blake3::Hasher;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Resolved, Use, World};
use proverb_syntax::{Kind, Node, Span};
use serde::{Deserialize, Serialize};

pub type Revision = [u8; 32];

/// Storage belongs to the build driver. A missing or invalid entry is a miss.
/// Entries are filed by identities (RFC 0056): the archive by its file's
/// identity, the slot by its item's, never by a number.
pub trait SourceCache: Sync {
    fn read(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
    ) -> Option<Vec<u8>>;
    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
        bytes: Vec<u8>,
    );
}

#[derive(Default)]
pub struct Reuse {
    pub reused: usize,
    pub recomputed: usize,
}

impl Reuse {
    pub(crate) fn record(&mut self, hit: bool) {
        self.reused += usize::from(hit);
        self.recomputed += usize::from(!hit);
    }
}

pub(crate) struct Revisions {
    bodies: Revision,
    layout: Revision,
    standard: Vec<bool>,
    modules: Vec<(Revision, Vec<ItemId>)>,
    function_headers: Vec<Option<Revision>>,
    pub(crate) identities: Identities,
}

fn write(hash: &mut Hasher, value: &impl Serialize) {
    postcard::serialize_with_flavor(value, HashBytes(hash))
        .expect("source revision data is serializable");
}

struct HashBytes<'a>(&'a mut Hasher);

impl postcard::ser_flavors::Flavor for HashBytes<'_> {
    type Output = ();

    fn try_extend(&mut self, bytes: &[u8]) -> postcard::Result<()> {
        self.0.update(bytes);
        Ok(())
    }

    fn try_push(&mut self, byte: u8) -> postcard::Result<()> {
        self.try_extend(&[byte])
    }

    fn finalize(self) -> postcard::Result<()> {
        Ok(())
    }
}

fn finish(hash: Hasher) -> Revision {
    *hash.finalize().as_bytes()
}

fn bytes(hash: &mut Hasher, data: &[u8]) {
    hash.update(&(data.len() as u64).to_le_bytes());
    hash.update(data);
}

fn uses_in(uses: &[Use], start: u32, end: u32) -> &[Use] {
    let from = uses.partition_point(|name| name.at < start);
    let to = uses.partition_point(|name| name.at < end);
    &uses[from..to]
}

fn binding(hash: &mut Hasher, name: &Use, anchor: u32) {
    write(hash, &(name.at as i64 - anchor as i64));
    if let Def::Local(local) = name.def {
        // Local declarations use a relative index in a body revision.
        // Keep this alternate encoding apart from ordinary Def variants.
        hash.update(&[255]);
        write(
            hash,
            &(
                local.decl as i64 - anchor as i64,
                local.kind,
                local.type_namespace,
            ),
        );
    } else {
        write(hash, &name.def);
    }
}

/// Visit only the declarations of a selected tree. A function's body is
/// independent, and any nested function declarations are indexed separately
/// by resolution. A signature shard uses the original anchors because it
/// retains syntax references for later diagnostics and declaration queries.
fn project(
    node: Node<'_>,
    text: &str,
    uses: &[Use],
    anchor: u32,
    semantic: &mut Hasher,
    anchored: &mut Hasher,
    dependencies: &mut Vec<ItemId>,
) {
    let anchor = if node.kind() == Kind::FnItem {
        node.index()
    } else {
        anchor
    };
    semantic.update(&[0, node.kind() as u8]);
    anchored.update(&node.index().to_le_bytes());
    anchored.update(&node.span().start.to_le_bytes());
    // A named function's signature stores header positions. Its body's
    // end can move without moving any of them.
    if node.kind() != Kind::FnItem || node.child(Kind::Ident).is_none() {
        anchored.update(&node.span().end.to_le_bytes());
    }
    if node.is_token() {
        bytes(semantic, node.text(text).as_bytes());
        let uses = uses_in(uses, node.index(), node.end_index());
        let count = (uses.len() as u64).to_le_bytes();
        semantic.update(&count);
        anchored.update(&count);
        for name in uses {
            binding(semantic, name, anchor);
            binding(anchored, name, 0);
            if let Def::Item(item) = name.def {
                dependencies.push(item);
            }
        }
    } else {
        for child in node
            .children()
            .filter(|child| !(node.kind() == Kind::FnItem && child.kind() == Kind::Block))
        {
            project(child, text, uses, anchor, semantic, anchored, dependencies);
        }
        semantic.update(&[1]);
    }
}

impl Revisions {
    pub(crate) fn new(resolved: &Resolved, target: proverb_target::Target) -> Self {
        let world = &resolved.world;
        let mut layout = Hasher::new();
        write(&mut layout, &target);
        for module in &world.modules {
            write(&mut layout, &(module.package, &module.path, &module.files));
        }
        let mut function_headers = vec![None; world.items.len()];
        let mut items = vec![FastMap::default(); world.files.len()];
        for (i, item) in world.items.iter().enumerate() {
            write(
                &mut layout,
                &(&item.name, item.kind, item.vis, item.module, item.file),
            );
            if item.kind == ItemKind::Fn {
                items[item.file.0 as usize].insert(item.node, i);
            }
        }
        let mut modules = Vec::with_capacity(world.files.len());
        let mut shared_headers = Vec::new();
        let mut standard = Vec::with_capacity(world.files.len());
        for file in &world.files {
            write(&mut layout, &(&file.path, file.module));
            let std = world.in_std(file.module);
            if std {
                layout.update(blake3::hash(file.text.as_bytes()).as_bytes());
            }
            standard.push(std);
        }
        let layout = finish(layout);
        let mut environment = Hasher::new();
        environment.update(&layout);
        for (index, file) in world.files.iter().enumerate() {
            if standard[index] {
                // Embedded std is fixed by the compiler and target cache
                // context. Its numeric declaration identities are in layout.
                modules.push(([0; 32], vec![]));
                continue;
            }
            let names = &resolved.files[index];
            let mut anchored = Hasher::new();
            let mut module_dependencies = Vec::new();
            for decl in file.parsed.tree.root().children() {
                if decl.kind() == Kind::TraitItem
                    && let Some(members) = decl.child(Kind::ItemList)
                {
                    // Interned associated types identify the member by this
                    // token. Unlike other declaration anchors, that token
                    // can occur inside an artifact owned by a different module.
                    for member in members
                        .children()
                        .filter(|member| member.kind() == Kind::TypeItem)
                    {
                        write(
                            &mut environment,
                            &member.child(Kind::Ident).map(|name| name.index()),
                        );
                    }
                }
                let mut header = Hasher::new();
                let mut dependencies = Vec::new();
                project(
                    decl,
                    &file.text,
                    &names.uses,
                    decl.index(),
                    &mut header,
                    &mut anchored,
                    &mut dependencies,
                );
                let key = finish(header);
                anchored.update(&key);
                if decl.kind() == Kind::FnItem
                    && decl.child(Kind::Logic).is_none()
                    && let Some(id) = items[index].get(&decl.index())
                {
                    function_headers[*id] = Some(key);
                } else if decl.kind() != Kind::UseItem {
                    environment.update(&key);
                    shared_headers.extend(dependencies.iter().copied());
                }
                module_dependencies.extend(dependencies);
            }
            for &index in &names.local_functions {
                let decl = file.parsed.tree.node(index);
                let mut header = Hasher::new();
                project(
                    decl,
                    &file.text,
                    &names.uses,
                    index,
                    &mut header,
                    &mut anchored,
                    &mut shared_headers,
                );
                let key = finish(header);
                environment.update(&key);
                anchored.update(&key);
            }
            modules.push((finish(anchored), module_dependencies));
        }
        // Alias expansion, layout and method selection can consult these
        // shared declarations indirectly. Include their referenced headers.
        for id in shared_headers {
            if let Some(header) = function_headers[id.0 as usize] {
                environment.update(&header);
            }
        }
        Self {
            bodies: finish(environment),
            layout,
            standard,
            modules,
            function_headers,
            identities: Identities::new(world),
        }
    }

    pub(crate) fn signature_shard(&self, start: usize, end: usize) -> Revision {
        let mut hash = Hasher::new();
        hash.update(if self.standard[start..end].iter().all(|std| *std) {
            &self.layout
        } else {
            &self.bodies
        });
        write(&mut hash, &(start, end));
        for (module, dependencies) in &self.modules[start..end] {
            hash.update(module);
            for id in dependencies {
                if let Some(header) = self.function_headers[id.0 as usize] {
                    hash.update(&header);
                }
            }
        }
        finish(hash)
    }

    pub(crate) fn body(&self, resolved: &Resolved, signature: &FnSig, id: FnId) -> Revision {
        let file = resolved.world.file(signature.file);
        if self.standard[signature.file.0 as usize] {
            let mut hash = Hasher::new();
            hash.update(&self.layout);
            write(&mut hash, &(signature.file, signature.node, id));
            return finish(hash);
        }
        let decl = file.parsed.tree.node(signature.node);
        let root = decl.span().start;
        let mut hash = Hasher::new();
        hash.update(&self.bodies);
        hash.update(&signature.file.0.to_le_bytes());
        hash.update(&id.0.to_le_bytes());
        bytes(&mut hash, decl.text(&file.text).as_bytes());
        // The tree may contain synthesized/selected cfg forms. Hash relative
        // shape and spans as used by cached node references.
        let mut shape = Vec::with_capacity((decl.end_index() - decl.index()) as usize * 13);
        for index in decl.index()..decl.end_index() {
            let node = file.parsed.tree.node(index);
            shape.push(node.kind() as u8);
            shape.extend_from_slice(&(node.end_index() - index).to_le_bytes());
            shape.extend_from_slice(&node.span().start.wrapping_sub(root).to_le_bytes());
            shape.extend_from_slice(&node.span().end.wrapping_sub(root).to_le_bytes());
        }
        bytes(&mut hash, &shape);
        let used = &resolved.files[signature.file.0 as usize].uses;
        let used = uses_in(used, decl.index(), decl.end_index());
        hash.update(&(used.len() as u64).to_le_bytes());
        for name in used {
            binding(&mut hash, name, decl.index());
            if let Def::Item(item) = name.def
                && let Some(revision) = self.function_headers[item.0 as usize]
            {
                hash.update(&revision);
            }
        }
        // Named bindings already come from fresh resolution. Method lookup
        // additionally observes traits brought into range by glob, anonymous
        // and block imports, including imports with no written method name.
        resolved.trait_imports(signature.file, decl.span(), |scope, traits| {
            let mut traits: Vec<_> = traits.iter().map(|id| id.0).collect();
            traits.sort_unstable();
            let relative = scope.map(|span| {
                (
                    span.start as i64 - root as i64,
                    span.end as i64 - root as i64,
                )
            });
            write(&mut hash, &(relative, traits));
        });
        finish(hash)
    }
}

/// A call: its node, the function, its type arguments and what meets
/// each bound.
type EncodedCall = (
    u32,
    FnId,
    Vec<Ty>,
    Option<Vec<crate::check::CallImpl>>,
    Vec<(u32, Ty)>,
);

/// The declarations a stored result names, by identity (RFC 0056). In the
/// stored result, an `ItemId`, `FnId` or `ImplId` is a position in this
/// table, and an associated type's member token is counted from its
/// trait's declaration.
#[derive(Default)]
struct Naming {
    table: Vec<Identity>,
    at: FastMap<Identity, u32>,
}

impl Naming {
    fn name(&mut self, identity: Option<Identity>) -> Option<u32> {
        let identity = identity?;
        Some(*self.at.entry(identity).or_insert_with(|| {
            self.table.push(identity);
            self.table.len() as u32 - 1
        }))
    }
}

/// The functions and implementations of this build by where they are
/// declared. A place that declares more than one (none today) names
/// none of them, so a stored result that refers to it is a miss.
pub(crate) struct Lookup {
    fns: FastMap<(FileId, u32), Option<FnId>>,
    impls: FastMap<(FileId, u32), Option<ImplId>>,
}

impl Lookup {
    pub(crate) fn new(sigs: &Sigs) -> Self {
        let mut fns = FastMap::default();
        for (i, f) in sigs.fns.iter().enumerate() {
            fns.entry((f.file, f.node))
                .and_modify(|at: &mut Option<FnId>| *at = None)
                .or_insert(Some(FnId(i as u32)));
        }
        let mut impls = FastMap::default();
        for (i, d) in sigs.impls.iter().enumerate() {
            impls
                .entry((d.file, d.node))
                .and_modify(|at: &mut Option<ImplId>| *at = None)
                .or_insert(Some(ImplId(i as u32)));
        }
        Self { fns, impls }
    }
}

#[derive(Serialize, Deserialize)]
struct CheckedBody {
    /// the declarations named, by identity
    names: Vec<Identity>,
    arena: Interner,
    exprs: Vec<(u32, Ty)>,
    pats: Vec<(u32, Ty)>,
    locals: Vec<(u32, BodyLocal)>,
    calls: Vec<EncodedCall>,
    implementations: Vec<crate::ImplId>,
    call_input_indices: Vec<(u32, Vec<usize>)>,
    lends: Vec<(u32, u32, Mode)>,
    props: Vec<u32>,
    to_nat: Vec<u32>,
    unwritten: Vec<u32>,
    summaries: Vec<(Span, String, String)>,
    /// warnings about the body (RFC 0050 W1: stored with the result),
    /// with spans from the declaration's start
    warnings: Vec<proverb_syntax::Diagnostic>,
}

/// Move every span of a diagnostic by `by` bytes; none if one would leave
/// the file's range of offsets.
fn shift(d: &proverb_syntax::Diagnostic, by: i64) -> Option<proverb_syntax::Diagnostic> {
    let at = |span: Span| {
        let start = u32::try_from(i64::from(span.start) + by).ok()?;
        let end = u32::try_from(i64::from(span.end) + by).ok()?;
        Some(Span::new(start, end))
    };
    let mut d = d.clone();
    d.primary.span = at(d.primary.span)?;
    for label in &mut d.secondary {
        label.span = at(label.span)?;
    }
    for help in &mut d.help {
        for edit in &mut help.edits {
            edit.span = at(edit.span)?;
        }
    }
    Some(d)
}

/// A table's entries in the order of their nodes, so that the same
/// result always encodes to the same bytes (`--verify-incremental`).
fn sorted<V>(table: &FastMap<u32, V>) -> Vec<(&u32, &V)> {
    let mut entries: Vec<_> = table.iter().collect();
    entries.sort_unstable_by_key(|(node, _)| **node);
    entries
}

pub(crate) fn encode_body(
    sigs: &Sigs,
    world: &World,
    identities: &Identities,
    decl: Node<'_>,
    checked: &FnResult,
) -> Option<Vec<u8>> {
    if checked.diags.iter().any(|(_, d)| !d.is_warning()) {
        return None;
    }
    let body = checked.body.as_ref()?;
    let from = View {
        global: &sigs.interner,
        local: &body.local,
    };
    let mut arena = Interner::default();
    let mut memo = FastMap::default();
    let node = |index: u32| {
        (decl.index()..decl.end_index())
            .contains(&index)
            .then(|| index - decl.index())
    };
    let mut ty = |ty| import_type(&mut arena, from, ty, &mut memo);
    let exprs = sorted(&body.exprs)
        .into_iter()
        .map(|(&index, &value)| Some((node(index)?, ty(value))))
        .collect::<Option<_>>()?;
    let pats = sorted(&body.pats)
        .into_iter()
        .map(|(&index, &value)| Some((node(index)?, ty(value))))
        .collect::<Option<_>>()?;
    let props = body
        .props
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let unwritten = body
        .unwritten
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let to_nat = body
        .to_nat
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let locals = sorted(&body.locals)
        .into_iter()
        .map(|(&index, value)| {
            Some((
                node(index)?,
                BodyLocal {
                    ty: ty(value.ty),
                    ..*value
                },
            ))
        })
        .collect::<Option<_>>()?;
    let calls: Vec<EncodedCall> = sorted(&body.calls)
        .into_iter()
        .map(|(&index, call)| {
            let impls = match &call.impls {
                Some(impls) => Some(
                    impls
                        .iter()
                        .map(|c| c.map_types(&mut |t| Some(ty(t))))
                        .collect::<Option<Vec<_>>>()?,
                ),
                None => None,
            };
            Some((
                node(index)?,
                call.function,
                call.arguments.iter().copied().map(&mut ty).collect(),
                impls,
                // an entry's node is counted from its callee's declaration
                call.contract
                    .iter()
                    .map(|&(n, t)| {
                        let at = sigs.fns.unrecorded().get(call.function.0 as usize)?.node;
                        Some((n.checked_sub(at)?, ty(t)))
                    })
                    .collect::<Option<Vec<_>>>()?,
            ))
        })
        .collect::<Option<_>>()?;
    let start = decl.span().start;
    let call_input_indices = sorted(&body.call_input_indices)
        .into_iter()
        .map(|(&index, inputs)| Some((node(index)?, inputs.clone())))
        .collect::<Option<_>>()?;
    let lends = sorted(&body.lends)
        .into_iter()
        .map(|(&index, lending)| Some((node(index)?, node(lending.place)?, lending.mode)))
        .collect::<Option<_>>()?;
    let summaries = checked
        .locals
        .iter()
        .map(|(span, name, ty)| {
            Some((
                Span::new(span.start.checked_sub(start)?, span.end.checked_sub(start)?),
                name.clone(),
                ty.clone(),
            ))
        })
        .collect::<Option<_>>()?;
    let naming = std::cell::RefCell::new(Naming::default());
    let item = |id: ItemId| {
        naming
            .borrow_mut()
            .name(identities.item(world, id))
            .map(ItemId)
    };
    let fn_name = |id: FnId| {
        let f = sigs.fns.get(id.0 as usize)?;
        naming
            .borrow_mut()
            .name(identities.of(f.file, f.node))
            .map(FnId)
    };
    let impl_name = |id: ImplId| {
        let d = sigs.impls.get(id.0 as usize)?;
        naming
            .borrow_mut()
            .name(identities.of(d.file, d.node))
            .map(ImplId)
    };
    arena.map_items(&mut |id, token| {
        if let Some(token) = token {
            *token = token.checked_sub(world.items.get(id.0 as usize)?.node)?;
        }
        item(id)
    })?;
    let calls: Vec<EncodedCall> = calls
        .into_iter()
        .map(|(node, function, arguments, impls, contract)| {
            let impls = match impls {
                Some(impls) => Some(
                    impls
                        .iter()
                        .map(|c| c.map_names(&mut |id| item(id), &mut |id| impl_name(id)))
                        .collect::<Option<Vec<_>>>()?,
                ),
                None => None,
            };
            Some((node, fn_name(function)?, arguments, impls, contract))
        })
        .collect::<Option<_>>()?;
    let implementations = body
        .implementations
        .iter()
        .map(|&id| impl_name(id))
        .collect::<Option<_>>()?;
    postcard::to_allocvec(&CheckedBody {
        names: naming.into_inner().table,
        arena,
        exprs,
        pats,
        locals,
        calls,
        implementations,
        call_input_indices,
        lends,
        props,
        to_nat,
        unwritten,
        summaries,
        warnings: checked
            .diags
            .iter()
            .map(|(_, d)| shift(d, -i64::from(start)))
            .collect::<Option<_>>()?,
    })
    .ok()
}

pub(crate) fn decode_body(
    sigs: &Sigs,
    world: &World,
    identities: &Identities,
    lookup: &Lookup,
    file: FileId,
    decl: Node<'_>,
    wire: &[u8],
) -> Option<FnResult> {
    let CheckedBody {
        names,
        mut arena,
        exprs,
        pats,
        locals,
        calls,
        call_input_indices,
        lends,
        props,
        to_nat,
        unwritten,
        summaries,
        implementations,
        warnings,
    } = postcard::from_bytes(wire).ok()?;
    if !arena.standalone() {
        return None;
    }
    // every name must still be declared, as the same kind of declaration
    let place = |k: u32| identities.locate(names.get(k as usize)?);
    let item = |id: ItemId| identities.item_of(names.get(id.0 as usize)?);
    let fn_of = |id: FnId| *lookup.fns.get(&place(id.0)?)?;
    let impl_of = |id: ImplId| *lookup.impls.get(&place(id.0)?)?;
    arena.map_items(&mut |id, token| {
        let current = item(id)?;
        if let Some(token) = token {
            *token = token.checked_add(world.items[current.0 as usize].node)?;
        }
        Some(current)
    })?;
    let implementations = implementations
        .into_iter()
        .map(impl_of)
        .collect::<Option<Vec<_>>>()?;
    let from = View {
        global: &arena,
        local: &arena,
    };
    let mut into = Types::new(&sigs.interner);
    let mut memo = FastMap::default();
    let node = |relative| {
        decl.index()
            .checked_add(relative)
            .filter(|&index| index < decl.end_index())
    };
    let mut ty = |value| {
        arena
            .contains(value)
            .then(|| import_type(&mut into, from, value, &mut memo))
    };
    let exprs = exprs
        .into_iter()
        .map(|(index, value)| Some((node(index)?, ty(value)?)))
        .collect::<Option<_>>()?;
    let props = props.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let to_nat = to_nat.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let unwritten = unwritten
        .into_iter()
        .map(node)
        .collect::<Option<Vec<_>>>()?;
    let pats = pats
        .into_iter()
        .map(|(index, value)| Some((node(index)?, ty(value)?)))
        .collect::<Option<_>>()?;
    let locals = locals
        .into_iter()
        .map(|(index, value)| {
            Some((
                node(index)?,
                BodyLocal {
                    ty: ty(value.ty)?,
                    ..value
                },
            ))
        })
        .collect::<Option<_>>()?;
    let calls: FastMap<u32, BodyCall> = calls
        .into_iter()
        .map(|(index, function, arguments, impls, contract)| {
            let function = fn_of(function)?;
            let impls = match impls {
                Some(impls) => Some(
                    impls
                        .iter()
                        .map(|c| c.map_names(&mut |id| item(id), &mut |id| impl_of(id)))
                        .collect::<Option<Vec<_>>>()?,
                ),
                None => None,
            };
            let arguments = arguments.into_iter().map(&mut ty).collect::<Option<_>>()?;
            let impls = match impls {
                Some(impls) => Some(
                    impls
                        .iter()
                        .map(|c| c.map_types(&mut ty))
                        .collect::<Option<Vec<_>>>()?,
                ),
                None => None,
            };
            Some((
                node(index)?,
                BodyCall {
                    function,
                    arguments,
                    contract: contract
                        .into_iter()
                        .map(|(n, t)| {
                            let at = sigs.fns.unrecorded()[function.0 as usize].node;
                            Some((n.checked_add(at)?, ty(t)?))
                        })
                        .collect::<Option<_>>()?,
                    impls,
                },
            ))
        })
        .collect::<Option<_>>()?;
    let start = decl.span().start;
    let call_input_indices = call_input_indices
        .into_iter()
        .map(|(index, inputs)| Some((node(index)?, inputs)))
        .collect::<Option<_>>()?;
    let lends = lends
        .into_iter()
        .map(|(index, place, mode)| {
            Some((
                node(index)?,
                Lending {
                    place: node(place)?,
                    mode,
                },
            ))
        })
        .collect::<Option<_>>()?;
    let summaries = summaries
        .into_iter()
        .map(|(span, name, ty)| {
            let span = Span::new(start.checked_add(span.start)?, start.checked_add(span.end)?);
            (span.end <= decl.span().end).then_some((span, name, ty))
        })
        .collect::<Option<_>>()?;
    let callees = calls.iter().map(|(&node, c)| (node, c.function)).collect();
    Some(FnResult {
        callees,
        body: Some(Body {
            local: into.into_local(),
            exprs,
            pats,
            locals,
            calls,
            implementations,
            call_input_indices,
            lends,
            props,
            to_nat,
            unwritten,
        }),
        locals: summaries,
        diags: warnings
            .iter()
            .map(|d| Some((file, shift(d, i64::from(start))?)))
            .collect::<Option<_>>()?,
        logical: None,
    })
}
