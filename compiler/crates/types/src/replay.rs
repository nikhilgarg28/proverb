//! Revisions for local source artifacts. Resolution runs against the current
//! selected graph before replay, so changed and newly missing bindings are
//! observable even when the function's text is identical.

use crate::check::{Body, BodyCall, BodyLocal, FnResult, Lending};
use crate::ty::{FastMap, Interner, Ty, Types, View, import_type};
use crate::{FnId, FnSig, Mode, Sigs};
use blake3::Hasher;
use proverb_resolve::{Def, File, ItemId, ItemKind, Resolved, Use};
use proverb_syntax::{Kind, Node, Span};
use serde::{Deserialize, Serialize};

pub type Revision = [u8; 32];

#[derive(Clone, Copy)]
pub enum SourceKey {
    Graph(Revision),
    /// Scalar records contain no graph-local declarations. The key includes
    /// every direct call's currently resolved declaration and scalar types.
    Scalar(Revision),
}

#[derive(Clone, Copy)]
pub(crate) struct BodyRevisions {
    pub exact: Option<Revision>,
    /// Present when the checked result contains only scalar types and direct
    /// calls that were validated against the current resolved declarations.
    pub scalar: Option<Revision>,
}

/// Storage belongs to the build driver. A missing or invalid entry is a miss.
pub trait SourceCache: Sync {
    fn read(
        &self,
        stage: &'static str,
        module: usize,
        slot: usize,
        revision: SourceKey,
    ) -> Option<Vec<u8>>;
    fn write(
        &self,
        stage: &'static str,
        module: usize,
        slot: usize,
        revision: SourceKey,
        bytes: Vec<u8>,
    );
}

/// Keep each function's history in the same archive bucket when other
/// named functions or modules are inserted. The full revision still
/// validates the numeric references in the serialized body.
pub(crate) fn function_slots(sigs: &Sigs) -> Vec<usize> {
    let mut occurrences = FastMap::<_, u64>::default();
    sigs.fns
        .iter()
        .map(|signature| {
            let occurrence = occurrences
                .entry((signature.file, signature.name.as_str()))
                .or_default();
            let mut hash = Hasher::new_derive_key("Proverb source function slot v1");
            hash.update(&occurrence.to_le_bytes());
            hash.update(signature.name.as_bytes());
            *occurrence += 1;
            usize::from_le_bytes(
                hash.finalize().as_bytes()[..size_of::<usize>()]
                    .try_into()
                    .unwrap(),
            )
        })
        .collect()
}

#[derive(Default)]
pub struct Reuse {
    pub reused: usize,
    pub hit_work: std::time::Duration,
    pub recomputed: usize,
}

impl Reuse {
    pub fn record(&mut self, elapsed: Option<std::time::Duration>) {
        let hit = elapsed.is_some();
        self.hit_work += elapsed.unwrap_or_default();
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
        body_shape(&mut hash, &file.parsed.tree, decl);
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

fn body_shape(hash: &mut Hasher, tree: &proverb_syntax::Tree, decl: Node<'_>) {
    let root = decl.span().start;
    // The tree may contain synthesized or selected cfg forms.
    let mut shape = Vec::with_capacity((decl.end_index() - decl.index()) as usize * 13);
    for index in decl.index()..decl.end_index() {
        let node = tree.node(index);
        shape.push(node.kind() as u8);
        shape.extend_from_slice(&(node.end_index() - index).to_le_bytes());
        shape.extend_from_slice(&node.span().start.wrapping_sub(root).to_le_bytes());
        shape.extend_from_slice(&node.span().end.wrapping_sub(root).to_le_bytes());
    }
    bytes(hash, &shape);
}

/// A checked body with only scalar types and direct calls can resolve its
/// call sites again after declarations are renumbered. The syntax check
/// limits this path to operations whose typing never selects an impl or
/// reads a layout, an opaque binding or a contract.
pub(crate) struct ScalarReplay {
    pub revision: Revision,
    calls: FastMap<u32, FnId>,
}

#[derive(Serialize)]
enum Scalar {
    Unit,
    Bool,
    Char,
    Int(crate::IntTy),
    Never,
}

fn scalar(arena: &Interner, ty: Ty) -> Option<Scalar> {
    Some(match arena.global_kind(ty) {
        crate::Kind::Tuple(list) if arena.global_list(list).is_empty() => Scalar::Unit,
        crate::Kind::Bool => Scalar::Bool,
        crate::Kind::Char => Scalar::Char,
        crate::Kind::Int(int) => Scalar::Int(int),
        crate::Kind::Never => Scalar::Never,
        _ => return None,
    })
}

fn scalar_signature(hash: &mut Hasher, sigs: &Sigs, f: &FnSig) -> Option<()> {
    if f.logic
        || f.resource_step
        || f.owner.is_some()
        || f.trait_owner.is_some()
        || f.receiver.is_some()
        || !f.generics.is_empty()
        || !f.logical_results.is_empty()
        || !f.bounds.is_empty()
        || f.ret_mode != Mode::Val
    {
        return None;
    }
    write(hash, &scalar(&sigs.interner, f.ret)?);
    write(hash, &f.params.len());
    for param in &f.params {
        if param.mode != Mode::Val || param.proof_type.is_some() {
            return None;
        }
        write(hash, &scalar(&sigs.interner, param.ty)?);
    }
    Some(())
}

fn ordinary_function(file: &File, decl: Node<'_>) -> bool {
    use Kind as K;
    file.parsed.diags.is_empty()
        && decl.child(K::Block).is_some()
        && [K::Extern, K::TrustedNote, K::Needs, K::Gives, K::Attr]
            .into_iter()
            .all(|kind| decl.child(kind).is_none())
}

impl ScalarReplay {
    pub(crate) fn new(resolved: &Resolved, sigs: &Sigs, f: &FnSig) -> Option<Self> {
        use Kind as K;
        let world = &resolved.world;
        let file = world.file(f.file);
        if world.in_std(file.module) {
            return None;
        }
        let tree = &file.parsed.tree;
        let decl = tree.node(f.node);
        if !ordinary_function(file, decl) {
            return None;
        }
        let mut hash = Hasher::new_derive_key("Proverb scalar checked body v1");
        write(&mut hash, &sigs.target);
        scalar_signature(&mut hash, sigs, f)?;
        let uses = uses_in(
            &resolved.files[f.file.0 as usize].uses,
            decl.index(),
            decl.end_index(),
        );
        let mut calls = FastMap::default();
        let mut call_names = FastMap::default();
        for index in decl.index() + 1..decl.end_index() {
            let node = tree.node(index);
            let kind = node.kind();
            if !kind.is_token()
                && !matches!(
                    kind,
                    K::Vis
                        | K::Params
                        | K::Param
                        | K::Ret
                        | K::PathType
                        | K::PathSeg
                        | K::TupleType
                        | K::Block
                        | K::IfExpr
                        | K::ReturnExpr
                        | K::ExprStmt
                        | K::LetStmt
                        | K::IdentPat
                        | K::Lit
                        | K::PathExpr
                        | K::ParenExpr
                        | K::TupleExpr
                        | K::BinExpr
                        | K::PrefixExpr
                        | K::CallExpr
                        | K::Args
                )
            {
                return None;
            }
            if kind != K::CallExpr {
                continue;
            }
            let path = node.children().next()?;
            if path.kind() != K::PathExpr {
                return None;
            }
            let name = crate::items::last_segment(path)?;
            let binding = uses_in(uses, name.index(), name.end_index()).first()?;
            let Def::Item(item) = binding.def else {
                return None;
            };
            let id = *sigs.fn_of_item.get(&item)?;
            let target = world.item(item);
            let target_file = world.file(target.file);
            let signature = sigs.fns.get(id.0 as usize)?;
            if target.kind != ItemKind::Fn || world.in_std(target_file.module) {
                return None;
            }
            let target_decl = target_file.parsed.tree.node(target.node);
            if !ordinary_function(target_file, target_decl) {
                return None;
            }
            // Qualified binding and current scalar signature. Numeric FnIds
            // belong to this compilation and stay out of the receipt.
            write(
                &mut hash,
                &(
                    index - decl.index(),
                    &target_file.path,
                    &world.module(target.module).path,
                    &target.name,
                ),
            );
            scalar_signature(&mut hash, sigs, signature)?;
            calls.insert(index - decl.index(), id);
            call_names.insert(name.index(), item);
        }
        for name in uses {
            match name.def {
                Def::Local(local)
                    if !local.type_namespace
                        && (decl.index()..decl.end_index()).contains(&local.decl) =>
                {
                    hash.update(&[0]);
                    binding(&mut hash, name, decl.index());
                }
                Def::Module(_) => {
                    // Each terminal call binding is checked above.
                }
                Def::Item(item) if call_names.get(&name.at) == Some(&item) => {}
                Def::Builtin(id) => {
                    let &(spelling, _, _) = proverb_resolve::names::BUILTIN.get(id as usize)?;
                    if crate::IntTy::from_name(spelling).is_none()
                        && !matches!(spelling, "bool" | "char")
                    {
                        return None;
                    }
                    hash.update(&[1]);
                    binding(&mut hash, name, decl.index());
                }
                _ => return None,
            }
        }
        bytes(&mut hash, decl.text(&file.text).as_bytes());
        body_shape(&mut hash, tree, decl);
        Some(Self {
            revision: finish(hash),
            calls,
        })
    }
}

#[derive(Serialize, Deserialize)]
struct CheckedBody {
    arena: Interner,
    exprs: Vec<(u32, Ty)>,
    locals: Vec<(u32, BodyLocal)>,
    calls: Vec<(u32, FnId, Vec<Ty>)>,
    implementations: Vec<crate::ImplId>,
    call_input_indices: Vec<(u32, Vec<usize>)>,
    lends: Vec<(u32, u32, Mode)>,
    summaries: Vec<(Span, String, String)>,
}

// A source shift changes absolute node keys and their hash-bucket order.
// Visit nodes in source order before assigning wire-local type indices.
fn ordered_nodes<V>(nodes: &FastMap<u32, V>) -> Vec<(&u32, &V)> {
    let mut ordered: Vec<_> = nodes.iter().collect();
    ordered.sort_unstable_by_key(|(index, _)| **index);
    ordered
}

pub(crate) fn encode_body(
    sigs: &Sigs,
    decl: Node<'_>,
    checked: &FnResult,
    portable: Option<&ScalarReplay>,
) -> Option<Vec<u8>> {
    if !checked.diags.is_empty() {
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
    let exprs = ordered_nodes(&body.exprs)
        .into_iter()
        .map(|(&index, &value)| Some((node(index)?, ty(value))))
        .collect::<Option<_>>()?;
    let locals = ordered_nodes(&body.locals)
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
    let calls = ordered_nodes(&body.calls)
        .into_iter()
        .map(|(&index, call)| {
            let at = node(index)?;
            let function = if let Some(portable) = portable {
                if portable.calls.get(&at) != Some(&call.function) || !call.arguments.is_empty() {
                    return None;
                }
                FnId(0)
            } else {
                call.function
            };
            Some((
                at,
                function,
                call.arguments.iter().copied().map(&mut ty).collect(),
            ))
        })
        .collect::<Option<_>>()?;
    let start = decl.span().start;
    let call_input_indices = ordered_nodes(&body.call_input_indices)
        .into_iter()
        .map(|(&index, inputs)| Some((node(index)?, inputs.clone())))
        .collect::<Option<_>>()?;
    let lends = ordered_nodes(&body.lends)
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
    if let Some(portable) = portable
        && (!arena.scalar_only()
            || portable.calls.len() != body.calls.len()
            || !body.implementations.is_empty()
            || !body.lends.is_empty())
    {
        return None;
    }
    postcard::to_allocvec(&CheckedBody {
        arena,
        exprs,
        locals,
        calls,
        implementations: body.implementations.clone(),
        call_input_indices,
        lends,
        summaries,
    })
    .ok()
}

pub(crate) fn decode_body(
    sigs: &Sigs,
    decl: Node<'_>,
    wire: &[u8],
    portable: Option<&ScalarReplay>,
) -> Option<FnResult> {
    let CheckedBody {
        arena,
        exprs,
        locals,
        calls,
        call_input_indices,
        lends,
        summaries,
        implementations,
    } = postcard::from_bytes(wire).ok()?;
    if !arena.standalone()
        || implementations
            .iter()
            .any(|id| id.0 as usize >= sigs.impls.len())
    {
        return None;
    }
    if let Some(portable) = portable
        && (!arena.scalar_only()
            || portable.calls.len() != calls.len()
            || !implementations.is_empty()
            || !lends.is_empty())
    {
        return None;
    }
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
    let calls = calls
        .into_iter()
        .map(|(index, function, arguments)| {
            let function = if let Some(portable) = portable {
                if function != FnId(0) || !arguments.is_empty() {
                    return None;
                }
                *portable.calls.get(&index)?
            } else {
                function
            };
            sigs.fns.get(function.0 as usize)?;
            let arguments = arguments.into_iter().map(&mut ty).collect::<Option<_>>()?;
            Some((
                node(index)?,
                BodyCall {
                    function,
                    arguments,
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
    Some(FnResult {
        body: Some(Body {
            local: into.into_local(),
            exprs,
            locals,
            calls,
            implementations,
            call_input_indices,
            lends,
        }),
        locals: summaries,
        diags: vec![],
    })
}
