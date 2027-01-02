//! Typed expression templates. A definition has a job, body entry and
//! resident tree like a function. Its tree is private to this stage. A caller
//! is published only after its template calls have been placed.
pub(crate) mod initializers;
pub(crate) mod ordinary;
mod users;
pub(crate) use users::Users;

use crate::typed_out::macro_code::{
    Expand, Expanded, Implementation, Inputs, Prepare, Prepared, Projector, RecordValue, Rejection,
    StructInput,
};
use crate::{
    FnId, Sigs,
    ty::FastMap,
    typed_out::{SharedExport, SharedTree, Unsupported, fn_path},
};
use proverb_resolve::Resolved;
use proverb_typed::{
    Expr, ExprKind, TypedDecl,
    place::{ExpansionFailure, Scalar, Template},
};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

/// In a whole parameter splice the resolver points from the read to
/// the generated parameter and from that binder to the producer's Var.
/// Only evaluation follows the second edge. Placement uses the first.
pub(crate) fn operand(
    path: proverb_syntax::Node<'_>,
    binding: Option<proverb_resolve::Def>,
    lookup: impl FnOnce(u32) -> Option<proverb_resolve::Def>,
) -> Option<proverb_resolve::Def> {
    use proverb_resolve::{Def, LocalKind};
    use proverb_syntax::Kind as K;
    if let Some(Def::Local(local)) = binding
        && matches!(local.kind, LocalKind::Param | LocalKind::SelfValue)
        && path.parent().is_some_and(|p| p.kind() == K::Splice)
        && let Some(outer) = lookup(local.decl)
    {
        return Some(outer);
    }
    binding
}

/// A repeated list inherits its position through nested repetitions.
/// Do not cross an ordinary expression or a statement block.
pub(crate) fn array_fill(mut code: proverb_syntax::Node<'_>) -> bool {
    use proverb_syntax::Kind as K;
    while code.kind() == K::ForExpr && code.child(K::Dollar).is_some() {
        let Some(list) = code
            .parent()
            .filter(|n| n.kind() == K::Splice)
            .and_then(|n| n.parent())
        else {
            return false;
        };
        if list.kind() == K::ArrayExpr {
            return true;
        }
        let Some(parent) = list.parent().filter(|_| list.kind() == K::TemplateExpr) else {
            return false;
        };
        code = parent;
    }
    false
}

/// Whole-entry splices supply singleton declarations or sequences.
/// Never ignore a literal entry or unwrap a nested expression splice.
pub(crate) fn entry_splices(n: proverb_syntax::Node<'_>) -> Option<Vec<proverb_syntax::Node<'_>>> {
    use proverb_syntax::Kind as K;
    let mut entries = Vec::new();
    for hole in n.children().filter(|entry| !entry.is_token()) {
        if hole.kind() != K::Splice {
            return None;
        }
        entries.push(crate::check::first_expr(hole)?);
    }
    (!entries.is_empty()).then_some(entries)
}

/// A truly empty quote can construct any checked fragment sequence.
/// An unknown quote category can contain unparsed tokens. Never
/// discard them as though they were empty.
pub(crate) fn empty_quote(n: proverb_syntax::Node<'_>) -> bool {
    use proverb_syntax::Kind as K;
    n.kind() == K::TemplateExpr
        && n.children()
            .map(|c| c.kind())
            .eq([K::TemplateOpen, K::TemplateClose])
}

/// Work in one export request. Counts do not travel with the reusable
/// templates, so a live edit reports only what that request performed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MacroWork {
    /// Private entries and helpers needing a fresh body check. With a
    /// source cache these are also counted among typed-body misses.
    pub private_bodies: usize,
    /// Checked local executables restored for this export. The current
    /// constructors and each invocation still need validation.
    pub local_executable_hits: usize,
    /// Distinct interpreter requests, including rejected expansions.
    pub evaluations: usize,
    /// Calls replaced in successfully placed declarations, including
    /// nested uses. Placing the same argument twice is still one use.
    pub placements: usize,
    /// Generated functions whose checked body was transferred from
    /// the template during this request. Excludes body cache hits.
    pub placed_functions: usize,
}

#[derive(Default)]
pub(crate) struct Counts {
    local_executable_hits: AtomicUsize,
    evaluations: AtomicUsize,
    placements: AtomicUsize,
    pub(crate) placed_functions: AtomicUsize,
}

impl Counts {
    /// Advancing a resident may already have run a declaration program,
    /// even if it subsequently fell back to a full pass. Charge this
    /// request once. A failed speculative comparison is still work.
    pub(crate) fn take_preflight(&self) -> Self {
        Self {
            evaluations: self.evaluations.swap(0, Ordering::Relaxed).into(),
            placements: self.placements.swap(0, Ordering::Relaxed).into(),
            ..Self::default()
        }
    }

    pub(crate) fn report(&self, private_bodies: usize) -> MacroWork {
        MacroWork {
            private_bodies,
            local_executable_hits: self.local_executable_hits.load(Ordering::Relaxed),
            evaluations: self.evaluations.load(Ordering::Relaxed),
            placements: self.placements.load(Ordering::Relaxed),
            placed_functions: self.placed_functions.load(Ordering::Relaxed),
        }
    }
}

/// Retain only the types. In a live revision, locations must be
/// obtained from the current view of the ordinary function table.
#[derive(Clone)]
pub(crate) enum Code {
    Helper,
    Entry {
        ret: crate::ty::Ty,
        fallible: bool,
        /// Hidden indices stay behind an expression handle throughout
        /// checking. In particular, never pass them as runtime values.
        opaque: bool,
        params: Vec<crate::ty::Ty>,
        constants: Vec<usize>,
        options: Option<proverb_resolve::ItemId>,
        /// Position of the first collected argument, also listed in
        /// `constants` when it collects scalar values.
        rest: Option<usize>,
    },
}

/// (actual, formal) for all constants, including zero or more
/// instances of a final scalar parameter. The same projection drives
/// both constant checking and construction of the evaluation key.
pub(crate) fn constant_arguments(
    positions: &[usize],
    rest: Option<usize>,
    count: usize,
) -> impl Iterator<Item = (usize, usize)> + '_ {
    positions.iter().flat_map(move |&p| {
        let end = if Some(p) == rest {
            count
        } else {
            (p + 1).min(count)
        };
        (p..end).map(move |i| (i, p))
    })
}

/// The optional field receives T directly and omitted fields default
/// to None. Only the standard Option has this calling convention.
pub(crate) fn option_payload(
    sigs: &Sigs,
    option: Option<proverb_resolve::ItemId>,
    ty: crate::ty::Ty,
) -> Option<crate::ty::Ty> {
    let crate::ty::Kind::Adt(id, args) = sigs.interner.global_kind(ty) else {
        return None;
    };
    let [value] = sigs.interner.global_list(args) else {
        return None;
    };
    (Some(id) == option).then_some(*value)
}

/// The successful value of a checked fallible macro entry.
pub(crate) fn result_payload(
    world: &proverb_resolve::World,
    sigs: &Sigs,
    ty: crate::ty::Ty,
) -> Option<crate::ty::Ty> {
    use crate::ty::Kind;
    let Kind::Adt(id, args) = sigs.interner.global_kind(ty) else {
        return None;
    };
    let [ok, err] = sigs.interner.global_list(args) else {
        return None;
    };
    (world.is_lang(id, "result") && matches!(sigs.interner.global_kind(*err), Kind::Adt(e, _) if world.is_lang(e, "macros.error"))).then_some(*ok)
}

pub(crate) fn unit_enum(sigs: &Sigs, ty: crate::ty::Ty) -> Option<&crate::items::AdtSig> {
    let crate::ty::Kind::Adt(id, args) = sigs.interner.global_kind(ty) else {
        return None;
    };
    let adt = sigs.adts.get(&id)?;
    (adt.literal
        && adt.kind == crate::AdtKind::Enum
        && !adt.foreign
        && sigs.interner.global_list(args).is_empty()
        && adt.indices.is_empty()
        && adt
            .variants
            .iter()
            .all(|v| v.payload.is_empty() && !v.unlisted))
    .then_some(adt)
}

pub(crate) fn fixed_array(sigs: &Sigs, ty: crate::ty::Ty) -> Option<(crate::ty::Ty, u64)> {
    use crate::ty::Kind;
    let Kind::Array(elem, len) = sigs.interner.global_kind(ty) else {
        return None;
    };
    let Kind::Numeral(n) = sigs.interner.global_kind(len) else {
        return None;
    };
    Some((elem, n))
}

/// A nested record must have its own Literal evidence. The enclosing
/// declaration does not grant permission to embed an arbitrary ADT.
pub(crate) fn nested_record(sigs: &Sigs, ty: crate::ty::Ty) -> Option<&crate::items::AdtSig> {
    let crate::ty::Kind::Adt(id, args) = sigs.interner.global_kind(ty) else {
        return None;
    };
    let adt = sigs.adts.get(&id)?;
    (adt.literal
        && adt.kind == crate::AdtKind::Struct
        && sigs.interner.global_list(args).is_empty())
    .then_some(adt)
}

pub(crate) fn static_text(sigs: &Sigs, ty: crate::ty::Ty) -> bool {
    use crate::ty::{Kind, Std};
    matches!(sigs.interner.global_kind(ty), Kind::Std(Std::Static, args)
        if matches!(sigs.interner.global_list(args), [target] if matches!(sigs.interner.global_kind(*target), Kind::Str)))
}

/// Walk the checked layouts once per declaration, including shared
/// subrecords. Neither a long chain nor a cycle recurses on the host.
pub(crate) fn record_dependencies(
    sigs: &Sigs,
    option: Option<proverb_resolve::ItemId>,
    record: proverb_resolve::ItemId,
) -> Option<std::collections::BTreeSet<proverb_resolve::ItemId>> {
    use crate::ty::Kind;
    let mut pending = vec![(record, false)];
    let mut active = std::collections::BTreeSet::new();
    let mut done = std::collections::BTreeSet::new();
    while let Some((id, exit)) = pending.pop() {
        if exit {
            active.remove(&id);
            done.insert(id);
            continue;
        }
        if done.contains(&id) {
            continue;
        }
        if !active.insert(id) {
            return None;
        }
        pending.push((id, true));
        let adt = sigs.adts.get(&id)?;
        if adt.kind != crate::AdtKind::Struct
            || adt.tuple
            || adt.foreign
            || !adt.generics.is_empty()
            || !adt.indices.is_empty()
            || adt.phantom
        {
            return None;
        }
        for field in &adt.fields {
            if field.logical {
                return None;
            }
            let mut ty = field.ty;
            if let Some(inner) = option_payload(sigs, option, ty) {
                done.insert(option?);
                ty = inner;
            }
            let atom = fixed_array(sigs, ty).map_or(ty, |(elem, _)| elem);
            if matches!(
                sigs.interner.global_kind(atom),
                Kind::Bool | Kind::Int(_) | Kind::Char
            ) || static_text(sigs, atom)
            {
                continue;
            }
            if let Some(e) = unit_enum(sigs, atom) {
                done.insert(e.item);
            } else {
                pending.push((nested_record(sigs, atom)?.item, false));
            }
        }
    }
    done.remove(&record);
    Some(done)
}

pub(crate) fn record_value(
    sigs: &Sigs,
    option: Option<proverb_resolve::ItemId>,
    ty: crate::ty::Ty,
    v: &crate::constants::ConstValue,
) -> Option<RecordValue> {
    use crate::constants::ConstValue;
    if let Some((elem, n)) = fixed_array(sigs, ty) {
        return match v {
            ConstValue::Array(values) if values.len() as u64 == n => Some(RecordValue::Array(
                values
                    .iter()
                    .map(|v| record_value(sigs, option, elem, v))
                    .collect::<Option<_>>()?,
            )),
            ConstValue::Repeat(v, _) => Some(RecordValue::Repeat(
                Box::new(record_value(sigs, option, elem, v)?),
                n,
            )),
            _ => None,
        };
    }
    if static_text(sigs, ty) {
        let ConstValue::Placed(target, None) = v else {
            return None;
        };
        let ConstValue::Text(s) = target.as_ref() else {
            return None;
        };
        return Some(RecordValue::Text(s.clone()));
    }
    if let ConstValue::Struct(parts) = v {
        let adt = nested_record(sigs, ty)?;
        if adt.fields.len() != parts.len() {
            return None;
        }
        let mut fields = Vec::with_capacity(parts.len());
        for field in &adt.fields {
            let (_, value) = parts.iter().find(|(key, _)| key == &field.name)?;
            fields.push((
                field.name.clone(),
                record_value(sigs, option, field.ty, value)?,
            ));
        }
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        return Some(RecordValue::Record(fields));
    }
    if let Some(inner) = option_payload(sigs, option, ty) {
        let ConstValue::Variant(tag, args) = v else {
            return None;
        };
        let variant = sigs.adts.get(&option?)?.variants.get(*tag as usize)?;
        if variant.payload.len() != args.len() {
            return None;
        }
        let fields = args
            .iter()
            .map(|v| record_value(sigs, option, inner, v))
            .collect::<Option<_>>()?;
        return Some(RecordValue::Variant(variant.name.clone(), fields));
    }
    Some(RecordValue::Scalar(match v {
        ConstValue::Bool(b) => Scalar::Bool(*b),
        ConstValue::Char(c) => Scalar::Char(*c),
        ConstValue::Int(n) => Scalar::Int(*n as u128),
        ConstValue::Variant(i, fields) if fields.is_empty() => {
            let variant = unit_enum(sigs, ty)?.variants.get(*i as usize)?;
            return Some(RecordValue::Variant(variant.name.clone(), Vec::new()));
        }
        _ => return None,
    }))
}

/// Input records have the same representation at a macro entry and
/// when an ordinary helper borrows the checked value.
pub(crate) fn input_record(
    sigs: &Sigs,
    option: Option<proverb_resolve::ItemId>,
    adt: &crate::items::AdtSig,
) -> bool {
    adt.literal && input_fields(sigs, option, adt)
}

fn input_fields(
    sigs: &Sigs,
    option: Option<proverb_resolve::ItemId>,
    adt: &crate::items::AdtSig,
) -> bool {
    record_dependencies(sigs, option, adt.item).is_some()
}

impl Code {
    pub(crate) fn options(
        &self,
        resolved: &Resolved,
        sigs: &Sigs,
        f: &crate::FnSig,
        decl: proverb_syntax::Node<'_>,
    ) -> Option<proverb_resolve::ItemId> {
        match self {
            Self::Entry { options, .. } => *options,
            Self::Helper if decl.kind() == proverb_syntax::Kind::MacroItem => {
                let [_, record] = f.params.as_slice() else {
                    return None;
                };
                let crate::ty::Kind::Adt(id, _) = sigs.interner.global_kind(record.ty) else {
                    return None;
                };
                // Module generators receive a checked declaration and
                // positional arguments, never a derive options record.
                if resolved.world.record_input(f.file, f.node) {
                    return None;
                }
                // A nested derive list is a staged input, never a
                // literal options record. Identify it by resolved type.
                (!resolved.world.is_lang(id, "macros.const_array")).then_some(id)
            }
            Self::Helper => None,
        }
    }

    pub(crate) fn signature<'a>(&self, f: &'a crate::FnSig) -> std::borrow::Cow<'a, crate::FnSig> {
        match self {
            Self::Helper => std::borrow::Cow::Borrowed(f),
            Self::Entry { ret, params, .. } => {
                let mut own = f.clone();
                own.ret = *ret;
                for (param, ty) in own.params.iter_mut().zip(params) {
                    param.ty = *ty;
                }
                std::borrow::Cow::Owned(own)
            }
        }
    }
}

/// Code stored in an options record violates the same staging boundary
/// as the rejected options parameter. Keep the field diagnostics as labels
/// on that parameter, including their original spans, notes and repairs.
/// Only join signature errors in the very record resolved at this use.
pub(crate) fn explain_options(resolved: &Resolved, sigs: &Sigs, files: &mut [crate::FileTypes]) {
    use crate::codes::MACRO_STAGE;
    for &index in &sigs.macro_fns {
        let f = &sigs.fns[index];
        let tree = &resolved.world.file(f.file).parsed.tree;
        let Some(code) = sigs.macro_code.get(&(f.file.0, f.node)) else {
            continue;
        };
        let Some(id) = code.options(resolved, sigs, f, tree.node(f.node)) else {
            continue;
        };
        let Some(adt) = sigs
            .adts
            .get(&id)
            .filter(|a| a.file == f.file && !a.literal)
        else {
            continue;
        };
        let Some(param) = f.params.last() else {
            continue;
        };
        let span = tree.node(param.decl).span();
        let reports = &mut files[f.file.0 as usize].diags;
        let Some(at) = reports
            .iter()
            .position(|d| d.code == MACRO_STAGE && d.primary.span == span)
        else {
            continue;
        };
        let mut diagnostic = reports.remove(at);
        let fields = crate::check::named_fields(tree.node(resolved.world.item(adt.item).node));
        reports.retain(|d| {
            if d.code != MACRO_STAGE
                || !fields.iter().any(|(_, ty)| {
                    let range = ty.span();
                    range.start <= d.primary.span.start && d.primary.span.end <= range.end
                })
                || !sigs
                    .diags
                    .iter()
                    .any(|(file, original)| *file == f.file && original == d)
            {
                return true;
            }
            let mut label = d.primary.clone();
            label.text = format!("{}: {}", d.message, label.text);
            diagnostic.secondary.push(label);
            diagnostic.secondary.extend_from_slice(&d.secondary);
            diagnostic.related.extend_from_slice(&d.related);
            diagnostic.notes.extend_from_slice(&d.notes);
            diagnostic.help.extend_from_slice(&d.help);
            false
        });
        reports.push(diagnostic);
    }
}

/// Private computations are absent from the runtime export reader
/// index. On a constant edit, follow their resolved source reads,
/// including quote bodies and transitive initializers. Build only the
/// reachable edges. Shared chains are scanned once, even with cycles.
/// An ordinary body edit never constructs this graph.
pub(crate) fn constant_readers(
    resolved: &Resolved,
    sigs: &Sigs,
    changed: impl Fn(proverb_resolve::ItemId) -> bool,
    written: &mut Vec<crate::Job>,
) -> Option<()> {
    use proverb_resolve::{Def, ItemId, ItemKind};
    let mut callers: FastMap<ItemId, Vec<ItemId>> = FastMap::default();
    let mut roots = FastMap::default();
    let mut pending = vec![];
    for &i in &sigs.macro_fns {
        let f = &sigs.fns[i];
        let root = sigs.identities.item_at(f.file, f.node)?;
        roots.insert(root, i);
        pending.push(root);
    }
    let mut dirty = vec![];
    while let Some(id) = pending.pop() {
        let decl = resolved.world.item(id);
        let file = decl.file;
        let node = resolved.world.file(file).parsed.tree.node(decl.node);
        let uses = &resolved.files[file.0 as usize].uses;
        for u in uses.within(node.index()..node.end_index()) {
            if let Def::Item(next) = u.def
                && resolved.world.item(next).kind == ItemKind::Const
            {
                let users = callers.entry(next).or_default();
                if users.is_empty() {
                    if changed(next) {
                        dirty.push(next);
                    } else {
                        pending.push(next);
                    }
                }
                users.push(id);
            }
        }
    }
    while let Some(id) = dirty.pop() {
        if let Some(i) = roots.remove(&id) {
            written.push(crate::Job::Function(i));
        } else if let Some(users) = callers.remove(&id) {
            dirty.extend(users);
        }
    }
    Some(())
}

/// The signature decides the stage even if the helper only groups
/// handles or unpacks them and its body has no quotes.
pub(crate) fn contains_code(
    interner: &crate::ty::Interner,
    ty: crate::ty::Ty,
    code: &[Option<proverb_resolve::ItemId>],
) -> bool {
    match interner.global_kind(ty) {
        crate::ty::Kind::Adt(id, _) => code.contains(&Some(id)),
        crate::ty::Kind::Tuple(parts) => interner
            .global_list(parts)
            .iter()
            .any(|&part| contains_code(interner, part, code)),
        _ => false,
    }
}

impl Sigs {
    /// Called on the actual computation signature, before erasure.
    pub(crate) fn mentions_code_type(
        &self,
        f: &crate::FnSig,
        item: proverb_resolve::ItemId,
    ) -> bool {
        let has = |ty| contains_code(&self.interner, ty, &[Some(item)]);
        has(f.ret) || f.params.iter().any(|p| has(p.ty))
    }

    /// Callback lowering must distinguish the computation of a macro
    /// from ordinary code inside a quote in the very same declaration.
    pub(crate) fn computation_body(
        &self,
        resolved: &Resolved,
        f: &crate::FnSig,
    ) -> Option<proverb_resolve::macro_code::ExpressionBody> {
        if f.receiver.is_some() {
            return resolved.callback_body(f.file, f.node);
        }
        resolved.expression_body(self.identities.item_at(f.file, f.node)?)
    }

    pub fn computing_at(&self, resolved: &Resolved, f: &crate::FnSig, at: u32) -> bool {
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        self.computation(f, decl).is_some()
            && self
                .computation_body(resolved, f)
                .is_some_and(|code| !code.in_template(at))
    }

    /// An entry that only quotes an expression needs no evaluator.
    /// Inspect the current body even on a signature-cache hit.
    pub(crate) fn computation(
        &self,
        f: &crate::items::FnSig,
        decl: proverb_syntax::Node<'_>,
    ) -> Option<&Code> {
        use proverb_syntax::Kind as K;
        let own = self.macro_code.get(&(f.file.0, f.node))?;
        if decl.kind() == K::MacroItem
            && matches!(own, Code::Entry {constants, rest: None, options: None, fallible: false, opaque: false, ..} if constants.is_empty())
        {
            let mut statements = decl.child(K::Block)?.children().filter(|c| !c.is_token());
            if let Some(stmt) = statements.next()
                && stmt.kind() == K::ExprStmt
                && stmt.child(K::Semi).is_none()
                && stmt.child(K::TemplateExpr).is_some()
                && statements.next().is_none()
                && !stmt
                    .subtree()
                    .any(|n| n.kind() == K::Splice && n.child(K::PathExpr).is_none())
            {
                return None;
            }
        }
        Some(own)
    }

    pub(crate) fn library_template(&self, i: usize) -> bool {
        i < self.done_fns && self.library_templates.binary_search(&i).is_ok()
    }

    pub(crate) fn is_template(&self, i: usize) -> bool {
        self.library_template(i)
            || (!self.macro_fns.is_empty() && self.macro_fns.binary_search(&i).is_ok())
    }
}

pub(crate) fn guest_header(resolved: &Resolved, file: proverb_resolve::FileId, at: u32) -> bool {
    let file = resolved.world.file(file);
    let n = file.parsed.tree.node(at);
    matches!(
        n.kind(),
        proverb_syntax::Kind::ImplItem | proverb_syntax::Kind::StructItem
    ) && proverb_resolve::macro_code::guest_declaration(&file.text, n)
}

pub(crate) fn guest_record(resolved: &Resolved, item: proverb_resolve::ItemId) -> bool {
    let record = resolved.world.item(item);
    guest_header(resolved, record.file, record.node)
}

/// There is no separate runtime declaration for a macro. Keep the job's
/// position in the retained pages for incremental checking.
pub(crate) fn visible(resolved: &Resolved, sigs: &Sigs, (_, tree): &SharedExport) -> bool {
    sigs.macro_fns.is_empty()
        || !tree.as_ref().is_ok_and(|d| {
            sigs.macro_code.contains_key(&(d.file, d.node.0))
                || guest_header(resolved, proverb_resolve::FileId(d.file), d.node.0)
                || proverb_syntax::macros::is_macro_item(
                    resolved
                        .world
                        .file(proverb_resolve::FileId(d.file))
                        .parsed
                        .tree
                        .node(d.node.0),
                )
        })
}

use crate::typed_out::macro_code::{LocalImage, LocalUse, Program, Shared};
type Guest = (Program, Vec<(FnId, TypedDecl)>);
fn build_program(
    resolved: &Resolved,
    sigs: &Sigs,
    shared: Result<Vec<Shared>, Rejection>,
    code: &[(usize, usize)],
    found: &[crate::Found],
    resident: bool,
) -> Result<Guest, (usize, usize, Rejection)> {
    let mut program = crate::typed_out::macro_code::Program::default();
    let mut helpers = vec![];
    for &(k, i) in code {
        let body =
            found[k]
                .result
                .body
                .as_ref()
                .ok_or((k, i, "missing code body".to_string().into()))?;
        let slot = program
            .add(resolved, sigs, body, FnId(i as u32))
            .map_err(|err| {
                let mut failure = Rejection::from(err.what);
                if err.problem == Some(crate::typed_out::SourceProblem::MacroMove) {
                    let file = sigs.fns[i].file;
                    let span = resolved.world.file(file).parsed.tree.node(err.node).span();
                    failure.source = Some(Box::new((
                        file.0,
                        proverb_syntax::Diagnostic::new(
                            crate::codes::MACRO_STAGE,
                            failure.reason.clone(),
                            span,
                            "require Copy or move the value only once",
                        ),
                    )));
                }
                (k, i, failure)
            })?;
        // A live snapshot keeps a private slot for every checked
        // declaration. A one-shot export can discard helper trees.
        if resident && let Some(slot) = slot {
            helpers.push((FnId(i as u32), program.runs[slot].clone()));
        }
    }
    let (k, i) = code[0];
    for dep in shared.map_err(|why| (k, i, why))? {
        program
            .include_result(resolved, sigs, dep.index)
            .map_err(|e| (k, i, Rejection::from(e.what)))?;
        program.include_calls(resolved, sigs, dep.calls.into_iter());
        program.runs.push(dep.tree);
    }
    Ok((program, helpers))
}

/// Check the closed set before any caller is published. Reusing a
/// caller after a change to this set requires the placed tree, not only
/// the unchanged signature of the entry.
pub(crate) fn prepare(
    resolved: &Resolved,
    sigs: &Sigs,
    shared: Result<Vec<crate::typed_out::macro_code::Shared>, Rejection>,
    code: &[(usize, usize)],
    found: &mut [crate::Found],
    evaluation: Evaluation<'_>,
    resident: bool,
) -> Option<Prepared> {
    if code
        .iter()
        .any(|&(k, _)| found[k].result.diags.iter().any(|(_, d)| !d.is_warning()))
    {
        return None;
    }
    let run = || -> Result<_, (usize, usize, Rejection)> {
        let (mut program, helpers) = build_program(resolved, sigs, shared, code, found, resident)?;
        let (k, i) = code[0];
        let expand = evaluation
            .prepare_local(resolved, sigs, &mut program)
            .map_err(|err| (k, i, err))?;
        program.entries.extend(helpers);
        Ok((program.entries, expand))
    };
    match run() {
        Ok((entries, expand)) => {
            for (id, tree) in entries {
                if let Ok(j) = code.binary_search_by_key(&(id.0 as usize), |&(_, i)| i) {
                    found[code[j].0].tree = Some(Ok(Arc::new(tree)));
                }
            }
            Some(expand)
        }
        Err((k, i, Rejection { reason, source })) => {
            if let Some(source) = source {
                let (file, diagnostic) = *source;
                let span = diagnostic.primary.span;
                // Keep the error on its owner's job so an edit to just
                // this helper replaces it in the live report.
                let owner = code.iter().find(|&&(_, index)| {
                    let f = &sigs.fns[index];
                    if f.file.0 != file {
                        return false;
                    }
                    let decl = resolved.world.file(f.file).parsed.tree.node(f.node).span();
                    decl.start <= span.start && span.end <= decl.end
                });
                let job = owner.map_or(k, |&(job, _)| job);
                found[job]
                    .result
                    .diags
                    .push((proverb_resolve::FileId(file), diagnostic));
                return None;
            }
            let f = &sigs.fns[i];
            found[k].result.diags.push((
                f.file,
                proverb_syntax::Diagnostic::new(
                    crate::codes::MACRO_UNSUPPORTED,
                    "could not compute code",
                    f.name_span,
                    reason,
                ),
            ));
            None
        }
    }
}

/// The signature and checked code belong to the same immutable revision.
/// Interpreter runs cannot invoke placement or read another entry's cell.
/// In particular a recursive guest call is handled by the depth budget,
/// never a recursive wait on this lock.
struct Computed {
    witnesses: bool,
    signature: Arc<TypedDecl>,
    expand: Expand,
    results: Results,
}

type Cell<V> = Arc<OnceLock<Result<Arc<V>, ExpansionFailure>>>;
type Entries<K, V> = std::sync::Mutex<FastMap<K, Cell<V>>>;

/// Each immutable entry owns its own inputs. Lock only to locate a cell.
/// Never hold the index lock while running guest code or placing output.
fn cached<K: Eq + std::hash::Hash + Clone, V: ?Sized>(
    entries: &Entries<K, V>,
    key: &K,
    run: impl FnOnce() -> Result<Arc<V>, ExpansionFailure>,
) -> Result<Arc<V>, ExpansionFailure> {
    let cell = {
        let mut cache = entries.lock().unwrap();
        match cache.get(key) {
            Some(slot) => slot.clone(),
            None => cache.entry(key.clone()).or_default().clone(),
        }
    };
    cell.get_or_init(run).clone()
}

/// Module generators and implementation producers observe the same
/// declaration, including the distinction between empty enums and records.
fn subject_view(
    resolved: &Resolved,
    sigs: &Sigs,
    declaration: &crate::items::AdtSig,
    attributes: bool,
    subject_name: bool,
    field_names: bool,
) -> Result<StructInput, ExpansionFailure> {
    // The checked parameter chooses a single axis. The evaluator
    // transports either pack in source order using opaque ordinals.
    let variants = declaration.kind == crate::items::AdtKind::Enum;
    let count = if variants {
        declaration.variants.len()
    } else {
        declaration.fields.len()
    };
    Ok(StructInput {
        modes: None,
        parameters: declaration
            .generics
            .iter()
            .map(|g| g.name.clone())
            .collect(),
        arities: if variants {
            Some(
                declaration
                    .variants
                    .iter()
                    .map(|v| u32::try_from(v.payload.len()).map_err(|_| "too many variant fields"))
                    .collect::<Result<_, _>>()?,
            )
        } else {
            None
        },
        attributes: attributes
            .then(|| attribute_rows(resolved, sigs, declaration))
            .transpose()?,
        fields: u32::try_from(count).map_err(|_| "too many entries")?,
        name: subject_name.then(|| Arc::from(declaration.name.as_str())),
        field_names: field_names.then(|| {
            if variants {
                declaration
                    .variants
                    .iter()
                    .map(|v| v.name.clone())
                    .collect()
            } else {
                declaration.fields.iter().map(|f| f.name.clone()).collect()
            }
        }),
    })
}

/// Rebuild observed rows from this revision, also for a permutation
/// checked against an older signature. A field's ordinal follows its
/// source declaration, never the traversal order of a guest program.
fn attribute_rows(
    resolved: &Resolved,
    sigs: &Sigs,
    declaration: &crate::items::AdtSig,
) -> Result<crate::typed_out::macro_code::AttributeRows, ExpansionFailure> {
    use crate::constants::ConstValue;
    use proverb_resolve::{Def, ItemKind};
    use proverb_syntax::Kind as K;
    let reader = crate::items::Reader::new(resolved);
    let item = reader.item(declaration.item);
    let file = item.file;
    let option = reader.std().lang_item("option");
    let mut rows = Vec::new();
    let (list_kind, entry_kind, count) = if declaration.kind == crate::items::AdtKind::Enum {
        (K::VariantList, K::Variant, declaration.variants.len())
    } else {
        (K::FieldList, K::Field, declaration.fields.len())
    };
    if let Some(list) = reader.node(file, item.node).child(list_kind) {
        for field in list.children().filter(|n| n.kind() == entry_kind) {
            let mut row = Vec::new();
            for value in field
                .children()
                .filter(|n| n.kind() == K::Attr && n.child(K::FieldCheck).is_none())
                .flat_map(|a| a.children())
                .filter(|n| !n.is_token())
            {
                let inner = crate::check::unparen(value);
                let path = inner.child(K::PathExpr).unwrap_or(inner);
                let def =
                    crate::items::last_segment(path).and_then(|t| reader.def(file, t.index()));
                let key = match def {
                    Some(Def::Item(id)) if reader.item(id).kind == ItemKind::Struct => id,
                    _ => {
                        let ty = match def {
                            Some(Def::Item(id)) if reader.item(id).kind == ItemKind::Const => {
                                sigs.declared(&reader, id)
                            }
                            Some(Def::Member) => crate::constants::ConstCx::of_body(&reader, sigs)
                                .member(file, path)
                                .and_then(|c| crate::items::declared_const(sigs, &c))
                                .map(|(imp, k)| sigs.impls[imp.0 as usize].consts[k].ty),
                            _ => None,
                        }
                        .ok_or("expected a typed constant")?;
                        let crate::ty::Kind::Adt(id, _) = sigs.interner.global_kind(ty) else {
                            return Err("expected a record constant".into());
                        };
                        id
                    }
                };
                if row
                    .iter()
                    .any(|a: &crate::typed_out::macro_code::Attribute| a.key == key.0)
                {
                    return Err("duplicate field attribute".into());
                }
                let adt = sigs.adts.get(&key).ok_or("missing attribute declaration")?;
                let fields = if adt.fields.is_empty() {
                    Some(Vec::new())
                } else if let Ok(ConstValue::Struct(parts)) =
                    crate::constants::attribute_value(&reader, sigs, file, value, key)
                {
                    // Preserve declaration order even when initializers are reordered.
                    adt.fields
                        .iter()
                        .map(|field| {
                            let (_, v) = parts.iter().find(|(name, _)| name == &field.name)?;
                            let payload = option_payload(sigs, option, field.ty);
                            let scalar = if payload.is_some() {
                                // Check the source variant against the resolved Option.
                                // The evaluator constructs the erased tag independently.
                                let ConstValue::Variant(tag, args) = v else {
                                    return None;
                                };
                                let variant =
                                    sigs.adts.get(&option?)?.variants.get(*tag as usize)?;
                                match (variant.payload.len(), args.as_slice()) {
                                    (0, []) => return Some(None),
                                    (1, [payload]) => payload,
                                    _ => return None,
                                }
                            } else {
                                v
                            };
                            Some(Some(record_value(
                                sigs,
                                option,
                                payload.unwrap_or(field.ty),
                                scalar,
                            )?))
                        })
                        .collect()
                } else {
                    None
                };
                row.push(crate::typed_out::macro_code::Attribute { key: key.0, fields });
            }
            rows.push(row);
        }
    }
    if rows.len() != count {
        return Err("expected one attribute row per declaration entry".into());
    }
    Ok(rows.into())
}

/// Every observable field of the input must also participate in reuse,
/// including for failures. Nothing in the key supplies a placement site.
struct Producer {
    run: Projector,
    subject_name: bool,
    field_names: bool,
    attributes: bool,
    entries: Entries<Inputs, Implementation>,
}

enum Results {
    Opaque(OnceLock<Result<Arc<Expanded>, ExpansionFailure>>),
    Values {
        positions: Vec<usize>,
        source: bool,
        rest: Option<usize>,
        options: Option<Vec<bool>>,
        entries: Entries<Inputs, Expanded>,
    },
}

/// The checked parameter type fixes the boundaries, so only the
/// scalar leaves are needed to distinguish uses of the same entry.
fn tuple_parts(value: &Expr, parts: &mut Vec<Scalar>) -> Result<(), String> {
    match &value.kind {
        ExprKind::Lit(v) => {
            parts.push(Scalar::from_literal(v).ok_or("expected a scalar tuple leaf")?)
        }
        ExprKind::Tuple(fields) if fields.len() <= 12 => {
            for field in fields {
                tuple_parts(field, parts)?;
            }
        }
        _ => return Err("expected a tuple constant".into()),
    }
    Ok(())
}

/// The emitter has canonicalized the field order and supplied any
/// missing optional fields. An omitted value differs from false or zero.
fn option_values(record: &Expr, optional: &[bool]) -> Result<Vec<Option<RecordValue>>, String> {
    let ExprKind::Struct {
        fields, base: None, ..
    } = &record.kind
    else {
        return Err("expected an options record".into());
    };
    if fields.len() != optional.len() {
        return Err("wrong number of option fields".into());
    }
    fields
        .iter()
        .zip(optional)
        .map(|((_, field), &is_optional)| {
            let expr = if is_optional {
                let ExprKind::Variant { fields, .. } = &field.kind else {
                    return Err("expected optional field".into());
                };
                match fields.as_slice() {
                    [] => return Ok(None),
                    [value] => value,
                    _ => return Err("invalid optional field".into()),
                }
            } else {
                field
            };
            fn value(expr: &Expr) -> Result<RecordValue, String> {
                match &expr.kind {
                    ExprKind::Variant { variant, fields } => Ok(RecordValue::Variant(
                        variant.clone(),
                        fields.iter().map(value).collect::<Result<_, _>>()?,
                    )),
                    ExprKind::Struct {
                        fields, base: None, ..
                    } => {
                        let mut parts = fields
                            .iter()
                            .map(|(name, v)| value(v).map(|x| (name.clone(), x)))
                            .collect::<Result<Vec<_>, _>>()?;
                        parts.sort_by(|a, b| a.0.cmp(&b.0));
                        Ok(RecordValue::Record(parts))
                    }
                    ExprKind::Handle(target) => match &target.kind {
                        ExprKind::Lit(proverb_typed::Lit::Str(text)) => {
                            Ok(RecordValue::Text(text.clone()))
                        }
                        _ => Err("expected constant text".into()),
                    },
                    ExprKind::Lit(lit) => Scalar::from_literal(lit)
                        .map(RecordValue::Scalar)
                        .ok_or_else(|| "unsupported option value".into()),
                    ExprKind::Array(xs) => Ok(RecordValue::Array(
                        xs.iter().map(value).collect::<Result<_, _>>()?,
                    )),
                    ExprKind::Repeat {
                        value: element,
                        len: proverb_typed::LenKey::Lit(n),
                    } => Ok(RecordValue::Repeat(Box::new(value(element)?), *n)),
                    _ => Err("expected a constant option".into()),
                }
            }
            value(expr).map(Some)
        })
        .collect()
}

impl Computed {
    fn get(
        &self,
        args: &[Expr],
        counts: &Counts,
        spellings: impl FnOnce() -> Result<Vec<Arc<str>>, ExpansionFailure>,
    ) -> Result<Arc<Expanded>, ExpansionFailure> {
        let run = |key: &Inputs| {
            counts.evaluations.fetch_add(1, Ordering::Relaxed);
            (self.expand)(&self.signature, key)
        };
        match &self.results {
            Results::Opaque(cell) => cell
                .get_or_init(|| run(&Inputs::default()).map(Arc::new))
                .clone(),
            Results::Values {
                positions,
                source,
                rest,
                options,
                entries,
            } => {
                let (args, options) = if let Some(optional) = options {
                    let (record, positional) = args.split_last().ok_or("missing macro options")?;
                    (positional, Some(option_values(record, optional)?))
                } else {
                    (args, None)
                };
                let arity = rest
                    .map(|first| {
                        args.len()
                            .checked_sub(first)
                            .and_then(|n| u32::try_from(n).ok())
                            .ok_or("wrong number of arguments to a variadic macro")
                    })
                    .transpose()?;
                let text = if *source { spellings()? } else { Vec::new() };
                if *source && text.len() != args.len() {
                    return Err("source arguments differ from the checked signature".into());
                }
                let mut key = Inputs {
                    spellings: text,
                    names: vec![],
                    rest: arity,
                    choices: None,
                    fields: None,
                    options,
                    selection: None,
                    scalar_tail: rest.is_some_and(|p| positions.last() == Some(&p)),
                    constants: Vec::with_capacity(positions.len()),
                    tuples: vec![],
                };
                for (i, _) in constant_arguments(positions, *rest, args.len()) {
                    let value = args.get(i).ok_or("expected a constant at this use")?;
                    if let ExprKind::Lit(proverb_typed::Lit::Str(text)) = &value.kind {
                        key.names.push((i, Arc::from(text.as_str())));
                    } else if let ExprKind::Lit(lit) = &value.kind {
                        key.constants.push((
                            i,
                            Scalar::from_literal(lit).ok_or("expected a scalar value")?,
                        ));
                    } else {
                        let mut parts = vec![];
                        tuple_parts(value, &mut parts)?;
                        key.tuples.push((i, parts.into_boxed_slice()));
                    }
                }
                cached(entries, &key, || run(&key).map(Arc::new))
            }
        }
    }
}

#[derive(Clone)]
enum Binding {
    Producer(Arc<Producer>),
    Fixed(Arc<TypedDecl>),
    Computed(Arc<Computed>),
    Missing,
}

type Index = FastMap<String, Binding>;

struct Declaring {
    inputs: Box<[usize]>,
    // Index only local requests and only for programs with scalar reads.
    // Editing one producer must not walk all unrelated derive uses.
    subjects: FastMap<usize, Vec<proverb_resolve::ItemId>>,
}

#[derive(Clone)]
enum NamedInput {
    Record(Vec<Option<RecordValue>>),
    Scalars(Vec<(usize, Scalar)>),
}

type DeriveOptions = FastMap<proverb_resolve::ItemId, FastMap<String, NamedInput>>;

#[derive(Default, Clone)]
pub(crate) struct Templates {
    /// Functions evaluated before publication, including transitive scalar
    /// calls. Their identities survive sparse edits. A missing set means
    /// we cannot rule out a dependency on any local macro program.
    declaring: Option<Arc<Declaring>>,
    pub(crate) ordinary: ordinary::Ordinary,
    by_path: Option<Arc<Index>>,
    // One checked input per invocation. The evaluator cache itself
    // uses the values, independent of the spelling or subject identity.
    options: Arc<DeriveOptions>,
}

impl Templates {
    pub(crate) fn affects_lookup(&self, sigs: &Sigs, i: usize) -> bool {
        match &self.declaring {
            Some(program) => program.inputs.binary_search(&i).is_ok(),
            None => (sigs.is_template(i) || self.ordinary.reads(i)) && sigs.has_local_producer(),
        }
    }

    /// The previous reverse edges identify the entries that need replacing.
    /// Follow the *current* evaluation reads to obtain a closed private
    /// program, even if a different helper is selected by the new body.
    /// Calls written inside a template will use the revision's lookup
    /// during placement. They are not guest calls.
    pub(crate) fn changed(
        resolved: &Resolved,
        sigs: &Sigs,
        jobs: &[crate::Job],
        edits: &[usize],
        computing: impl Fn(usize) -> bool,
        function_job: impl Fn(usize) -> Option<usize>,
    ) -> Option<Vec<(usize, usize)>> {
        use crate::Job;
        let roots = edits.iter().filter_map(|&job| match jobs[job] {
            Job::Function(i) if sigs.is_template(i) => Some(i),
            _ => None,
        });
        Self::closure(resolved, sigs, roots, computing)?
            .into_iter()
            .map(|i| function_job(i).map(|job| (job, i)))
            .collect()
    }

    /// Only evaluation reads pull a helper into the same checking stage.
    /// Use the same closure for initial publication and live replacement.
    fn closure(
        resolved: &Resolved,
        sigs: &Sigs,
        roots: impl Iterator<Item = usize>,
        computing: impl Fn(usize) -> bool,
    ) -> Option<std::collections::BTreeSet<usize>> {
        use std::collections::BTreeSet;
        let mut pending: BTreeSet<_> = roots.collect();
        let mut selected = BTreeSet::new();
        while let Some(i) = pending.pop_first() {
            if !selected.insert(i) {
                continue;
            }
            if !computing(i) {
                continue;
            }
            let f = &sigs.fns[i];
            for u in sigs.computation_body(resolved, f)?.evaluation {
                if let proverb_resolve::Def::Item(item) = u.def
                    && guest_record(resolved, item)
                {
                    // Constructing an environment reaches its method through
                    // trait evidence, without a direct source call.
                    for &candidate in &sigs.macro_fns {
                        let method = &sigs.fns[candidate];
                        if matches!(method.self_ty.map(|ty| sigs.interner.global_kind(ty)), Some(crate::ty::Kind::Adt(record,_)) if record==item)
                        {
                            pending.insert(candidate);
                        }
                    }
                }
                if let proverb_resolve::Def::Item(item) = u.def
                    && sigs.code_helpers.contains(&item)
                {
                    pending.insert(sigs.fn_of_item.get(&item)?.0 as usize);
                }
            }
        }
        Some(selected)
    }

    pub(crate) fn insert(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        i: usize,
        tree: Option<&SharedTree>,
        entry: Option<&Prepared>,
    ) {
        let path = fn_path(resolved, sigs, FnId(i as u32));
        let f = &sigs.fns[i];
        let code = sigs.macro_code.get(&(f.file.0, f.node));
        let helper = sigs.library_template(i) || matches!(code, Some(Code::Helper));
        let value = match (tree.and_then(|r| r.as_ref().ok()), entry) {
            (
                _,
                Some(Prepared {
                    projector: Some(run),
                    subject_readers,
                    field_readers,
                    attribute_readers,
                    ..
                }),
            ) if helper
                && resolved.world.file(f.file).parsed.tree.node(f.node).kind()
                    == proverb_syntax::Kind::MacroItem =>
            {
                Binding::Producer(Arc::new(Producer {
                    run: run.clone(),
                    subject_name: subject_readers.contains(&path),
                    field_names: field_readers.contains(&path),
                    attributes: attribute_readers.contains(&path),
                    entries: Default::default(),
                }))
            }
            _ if helper => Binding::Missing,
            (None, _) => Binding::Missing,
            (Some(tree), None) => Binding::Fixed(tree.clone()),
            (Some(tree), Some(expand)) => Binding::Computed(Arc::new(Computed {
                witnesses: expand.witnesses.contains(&path),
                signature: tree.clone(),
                expand: expand.run.clone(),
                results: match code {
                    Some(Code::Entry {
                        constants,
                        rest,
                        options,
                        ..
                    }) if !constants.is_empty()
                        || rest.is_some()
                        || options.is_some()
                        || expand.readers.contains(&path) =>
                    {
                        Results::Values {
                            rest: *rest,
                            options: options.map(|id| {
                                let option = resolved.world.lang_item("option");
                                sigs.adts[&id]
                                    .fields
                                    .iter()
                                    .map(|field| option_payload(sigs, option, field.ty).is_some())
                                    .collect()
                            }),
                            positions: constants.clone(),
                            source: expand.readers.contains(&path),
                            entries: Default::default(),
                        }
                    }
                    _ => Results::Opaque(OnceLock::new()),
                },
            })),
        };
        Arc::make_mut(self.by_path.get_or_insert_with(Arc::default)).insert(path, value);
    }

    /// The declaration epoch and all quotation bodies are unchanged.
    /// Reusing the published methods requires the same selected header,
    /// field evidence and captured projections for every changed request.
    /// The expression graph itself is opaque, so always re-emit its jobs.
    pub(crate) fn revalidate(
        &self,
        old: &Self,
        resolved: &Resolved,
        sigs: &Sigs,
        counts: &Counts,
        rebuilt: impl Iterator<Item = usize>,
    ) -> Option<Vec<FnId>> {
        use crate::typed_out::macro_code::EvaluatedBody;
        let declaring = old.declaring.as_ref()?;
        if self.ordinary != old.ordinary {
            return None;
        }
        let mut methods = Vec::new();
        let mut compared = false;
        for i in rebuilt {
            let Some(subjects) = declaring.subjects.get(&i) else {
                continue;
            };
            let path = fn_path(resolved, sigs, FnId(i as u32));
            let mut expression = false;
            for subject in subjects {
                let adt = sigs.adts.get(subject)?;
                let before = old.evaluate(resolved, sigs, &path, adt, counts).ok()?;
                let after = self.evaluate(resolved, sigs, &path, adt, counts).ok()?;
                if before.constructor != after.constructor
                    || before.parameters != after.parameters
                    || before.result_count != after.result_count
                    || before.requirements != after.requirements
                {
                    return None;
                }
                match (&before.body, &after.body) {
                    (EvaluatedBody::Members(x), EvaluatedBody::Members(y)) if x == y => {}
                    (EvaluatedBody::Expression(_), EvaluatedBody::Expression(_)) => {
                        expression = true
                    }
                    _ => return None,
                }
                compared = true;
            }
            if expression {
                let f = &sigs.fns[i];
                let entry = sigs.identities.item_at(f.file, f.node)?;
                methods.extend_from_slice(sigs.trait_bodies(resolved, entry)?);
            }
        }
        compared.then_some(methods)
    }

    pub(crate) fn implementation(
        &self,
        resolved: &Resolved,
        sigs: &Sigs,
        path: &str,
        declaration: &crate::items::AdtSig,
        counts: &Counts,
    ) -> Result<Arc<Implementation>, ExpansionFailure> {
        let result = self.evaluate(resolved, sigs, path, declaration, counts)?;
        counts.placements.fetch_add(1, Ordering::Relaxed);
        Ok(result)
    }

    pub(crate) fn evaluate(
        &self,
        resolved: &Resolved,
        sigs: &Sigs,
        path: &str,
        declaration: &crate::items::AdtSig,
        counts: &Counts,
    ) -> Result<Arc<Implementation>, ExpansionFailure> {
        if let Some(output) = sigs.composed_output(declaration.item, path) {
            let (entry, mut input) = sigs.record_inputs(resolved, output.request)?;
            let Some(Binding::Producer(producer)) =
                self.by_path.as_ref().and_then(|table| table.get(&entry))
            else {
                return Err(format!("missing item producer `{entry}`").into());
            };
            input.selection = Some((output.position, output.name.clone(), output.site.clone()));
            return cached(&producer.entries, &input, || {
                counts.evaluations.fetch_add(1, Ordering::Relaxed);
                (producer.run)(&entry, &input).map(Arc::new)
            });
        }
        let Some(Binding::Producer(producer)) =
            self.by_path.as_ref().and_then(|table| table.get(path))
        else {
            return Err(format!("no checked declaring macro for `{path}`").into());
        };
        let subject = subject_view(
            resolved,
            sigs,
            declaration,
            producer.attributes,
            producer.subject_name,
            producer.field_names,
        )?;
        // Evaluate exactly the inputs used for lookup, including any
        // record of named arguments supplied alongside the subject.
        let mut input = Inputs {
            fields: Some((0, subject)),
            ..Default::default()
        };
        match self
            .options
            .get(&declaration.item)
            .and_then(|entries| entries.get(path))
        {
            Some(NamedInput::Record(fields)) => input.options = Some(fields.clone()),
            Some(NamedInput::Scalars(args)) => input.constants.clone_from(args),
            None => {}
        }
        cached(&producer.entries, &input, || {
            counts.evaluations.fetch_add(1, Ordering::Relaxed);
            (producer.run)(path, &input).map(Arc::new)
        })
    }

    pub(crate) fn requirements(
        &self,
        path: &str,
        args: &[Expr],
        counts: &Counts,
        spellings: impl FnOnce() -> Result<Vec<Arc<str>>, ExpansionFailure>,
    ) -> Result<Option<Arc<Expanded>>, ExpansionFailure> {
        match self.by_path.as_ref().and_then(|index| index.get(path)) {
            Some(Binding::Computed(c)) if c.witnesses => c.get(args, counts, spellings).map(Some),
            _ => Ok(None),
        }
    }

    pub(crate) fn place(
        &self,
        resolved: &Resolved,
        tree: &mut TypedDecl,
        counts: &Counts,
    ) -> Result<(), Unsupported> {
        let Some(index) = &self.by_path else {
            return Ok(());
        };
        // Use the written arguments before typed lowering strips
        // parentheses, rewrites literals or expands a nested call.
        let file = tree.file;
        let spellings = |at: Option<proverb_typed::NodeId>| {
            use proverb_syntax::Kind as K;
            let at = at.ok_or("a generated call has no argument source")?;
            let f = resolved.world.file(proverb_resolve::FileId(file));
            let call = f.parsed.tree.node(at.0);
            if call.kind() != K::BangExpr {
                return Err("expected a written macro call".into());
            }
            Ok(call
                .children()
                .filter(|c| !c.is_token() && c.kind() != K::MacroOption)
                .skip(1)
                .map(|n| Arc::<str>::from(n.text(&f.text)))
                .collect())
        };
        let find = |path: &str, args: &[Expr], at| match index.get(path) {
            None => Ok(None),
            Some(Binding::Fixed(t)) => Ok(Some(Template::Fixed(t))),
            Some(Binding::Missing | Binding::Producer(_)) => {
                Err(format!("no checked template for `{path}`").into())
            }
            Some(Binding::Computed(c)) => c
                .get(args, counts, || spellings(at))
                .map(|result| Some(Template::Shared(result.template.clone())))
                .map_err(|mut failure| {
                    failure.reason = format!("could not expand `{path}`: {}", failure.reason);
                    failure
                }),
        };
        let placed = proverb_typed::place::try_place_macros(
            tree,
            1 << 20,
            &|p| index.contains_key(p),
            &find,
        )
        .map_err(|e| Unsupported {
            node: e.node.0,
            what: e.what,
            problem: Some(crate::typed_out::SourceProblem::MacroExpansion),
        })?;
        if placed != 0 {
            counts.placements.fetch_add(placed, Ordering::Relaxed);
        }
        Ok(())
    }
}

/// A method list determines the caller's lookup table. Keep the checked
/// private jobs and their guest together until the normal job reduction.
/// Ordinary runtime functions retain their own export jobs and diagnostics.
pub(crate) struct Early {
    pub templates: Templates,
    pub bodies: Vec<(usize, crate::Found)>,
}

/// One immutable library program per prefix. Concurrent first checks
/// may compile independently. Only a successful preparation is retained.
#[derive(Default)]
pub(crate) struct LibrarySlot {
    current: OnceLock<Box<LibraryGuest>>,
    local: std::sync::Mutex<Option<(&'static crate::MacroBackend, bytes::Bytes)>>,
    pub(crate) image: Option<bytes::Bytes>,
}
type Reuse<'a> = (&'static crate::MacroBackend, &'a LibrarySlot);
#[derive(Clone, Copy)]
pub(crate) struct Evaluation<'a> {
    pub check: Option<Prepare>,
    pub counts: &'a Counts,
    pub reuse: Option<Reuse<'a>>,
    pub reuse_local: bool,
}

impl Evaluation<'_> {
    // Retain at most one executable per prefix. No lock is held across
    // elaboration, and concurrent replacements can only cause misses.
    fn prepare_local(
        self,
        resolved: &Resolved,
        sigs: &Sigs,
        program: &mut Program,
    ) -> Result<Prepared, Rejection> {
        let check = self
            .check
            .ok_or_else(|| "this export has no macro evaluator".to_owned())?;
        let Some((backend, slot)) = self.reuse.filter(|_| self.reuse_local) else {
            return program.prepare_with(resolved, sigs, check);
        };
        let previous = slot
            .local
            .lock()
            .unwrap()
            .as_ref()
            .filter(|(owner, _)| std::ptr::eq(*owner, backend))
            .map(|(_, bytes)| bytes.clone());
        program.local = Some(LocalImage {
            previous,
            ..Default::default()
        });
        let prepared = program.prepare_with(resolved, sigs, check)?;
        match program
            .local
            .take()
            .and_then(|image| image.outcome.into_inner())
        {
            Some(LocalUse::Reused) => {
                self.counts
                    .local_executable_hits
                    .fetch_add(1, Ordering::Relaxed);
            }
            Some(LocalUse::Compiled(bytes)) => {
                *slot.local.lock().unwrap() = Some((backend, bytes));
            }
            None => {}
        }
        Ok(prepared)
    }
}

pub(crate) struct LibraryGuest {
    backend: &'static crate::MacroBackend,
    target: proverb_target::Target,
    producers: Vec<FnId>,
    prepared: Prepared,
}

impl Templates {
    /// Verification rebuilds its own evaluator from checked inputs. Load
    /// the same library program as lookup, without sharing evaluation cells.
    pub(crate) fn include_library(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        evaluator: Option<Prepare>,
        wanted: impl Fn(proverb_resolve::FileId) -> bool,
        reuse: Option<Reuse<'_>>,
    ) -> Result<(), (proverb_resolve::FileId, u32, &'static str, String)> {
        let Some(program) = &sigs.library_producers else {
            return Ok(());
        };
        let Some(req) = sigs
            .member_requests()
            .iter()
            .find(|r| r.origin.0 < sigs.done_files && wanted(r.file))
        else {
            return Ok(());
        };
        let error = |what, reason| (req.file, req.bound, what, reason);
        if let Some((backend, slot)) = reuse
            && let Some(saved) = slot.current.get()
            && std::ptr::eq(backend, saved.backend)
            && saved.target == sigs.target
        {
            self.attach_library(resolved, sigs, &saved.producers, &saved.prepared);
            return Ok(());
        }
        let mut guest = program
            .load()
            .map_err(|e| error("could not read the library producer", e.to_string()))?;
        let run = evaluator.ok_or_else(|| {
            error(
                "could not prepare the library producer",
                "this export has no macro evaluator".into(),
            )
        })?;
        if let Some((_, slot)) = reuse {
            guest.toolchain_image = slot.image.clone();
        }
        let prepared = guest
            .prepare_with(resolved, sigs, run)
            .map_err(|e| error("could not prepare the library producer", e.reason))?;
        self.attach_library(resolved, sigs, &guest.producers, &prepared);
        if let Some((backend, slot)) = reuse
            && slot.current.get().is_none()
        {
            let _ = slot.current.set(Box::new(LibraryGuest {
                backend,
                target: sigs.target,
                producers: guest.producers,
                prepared,
            }));
        }
        Ok(())
    }

    fn check_options(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        requests: &[crate::items::members::Request],
    ) -> Vec<(proverb_resolve::FileId, proverb_syntax::Diagnostic)> {
        let foreign = crate::foreign::Values::new(crate::Reader::new(resolved), sigs);
        let cx = crate::body_context(crate::items::Reader::new(resolved), sigs, &foreign, false);
        let mut errors = Vec::new();
        for request in requests {
            let id = sigs.fn_of_item[&request.entry];
            let f = &sigs.fns[id.0 as usize];
            let decl = cx.reader.node(f.file, f.node);
            let bound = cx.reader.node(request.file, request.bound);
            let record = sigs
                .macro_code
                .get(&(f.file.0, f.node))
                .and_then(|code| code.options(resolved, sigs, f, decl));
            let scalars = f.params.len() > 1
                && f.params[1..].iter().all(|param| {
                    matches!(
                        sigs.interner.global_kind(param.ty),
                        crate::ty::Kind::Bool | crate::ty::Kind::Int(_) | crate::ty::Kind::Char
                    )
                });
            if record.is_some() || scalars {
                if let Some(values) =
                    crate::check::derive_options(&cx, request, record, f, &mut errors)
                {
                    let values = if record.is_some() {
                        NamedInput::Record(values)
                    } else {
                        // Slot zero holds the declaration. Scalar positions
                        // match ordinary guest calls and enter the cache key.
                        let args = values
                            .into_iter()
                            .enumerate()
                            .map(|(i, value)| match value {
                                Some(RecordValue::Scalar(s)) => Some((i + 1, s)),
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>();
                        let Some(args) = args else {
                            errors.push((
                                request.file,
                                proverb_syntax::Diagnostic::new(
                                    crate::codes::MACRO_STAGE,
                                    "expected a scalar value for each named parameter",
                                    bound.span(),
                                    "supply a constant integer, character or boolean",
                                ),
                            ));
                            continue;
                        };
                        NamedInput::Scalars(args)
                    };
                    let path = fn_path(resolved, sigs, id);
                    let entries = Arc::make_mut(&mut self.options)
                        .entry(request.subject)
                        .or_default();
                    if entries.insert(path, values).is_some() {
                        errors.push((
                            request.file,
                            proverb_syntax::Diagnostic::new(
                                crate::codes::MACRO_STAGE,
                                "this derive was requested twice",
                                bound.span(),
                                "repeated derive",
                            ),
                        ));
                    }
                }
            } else if let Some(args) = bound.child(proverb_syntax::Kind::DeriveArgs) {
                errors.push((
                    request.file,
                    proverb_syntax::Diagnostic::new(
                        crate::codes::MACRO_UNSUPPORTED,
                        "this macro has no options parameter",
                        args.span(),
                        "unexpected derive arguments",
                    ),
                ));
            }
        }
        errors
    }

    // Producer::entries and all source observations belong to this check.
    fn attach_library(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        producers: &[FnId],
        prepared: &Prepared,
    ) {
        for id in producers {
            self.insert(resolved, sigs, id.0 as usize, None, Some(prepared));
        }
    }
}

pub(crate) fn before_lookup(
    resolved: &Resolved,
    sigs: &mut Sigs,
    evaluation: Evaluation<'_>,
    producers: crate::items::Producers,
) -> Option<Early> {
    if sigs.has_local_producer()
        && evaluation.check.is_some()
        && let Some(g) = &sigs.generated
        && !g.waiting.is_empty()
        && g.waiting.keys().all(|i| sigs.macro_fns.contains(i))
        && sigs
            .diags
            .iter()
            .all(|d| d.1.is_warning() || g.postponed.contains(d))
    {
        sigs.diags.retain(|d| !g.postponed.contains(d));
    }
    if sigs.member_requests().is_empty() || sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
        return None;
    }
    if evaluation.check.is_none() {
        let req = &sigs.member_requests()[0];
        let bound = resolved.world.file(req.file).parsed.tree.node(req.bound);
        sigs.diags.push((
            req.file,
            proverb_syntax::Diagnostic::new(
                crate::codes::MACRO_UNSUPPORTED,
                "could not generate the member list",
                bound.span(),
                "this check has no macro evaluator",
            ),
        ));
        return None;
    }
    let mut templates = Templates::default();
    if let Err((file, at, what, reason)) =
        templates.include_library(resolved, sigs, evaluation.check, |_| true, evaluation.reuse)
    {
        let bound = resolved.world.file(file).parsed.tree.node(at);
        sigs.diags.push((
            file,
            proverb_syntax::Diagnostic::new(crate::codes::MACRO_STAGE, what, bound.span(), reason),
        ));
        return None;
    }
    // Only local declaration producers need client code before lookup.
    // Otherwise leave it to ordinary body jobs, which record dependencies
    // and can reuse a checked macro when only its helper changes.
    let code = if sigs.has_local_producer() {
        let mut code = declaration_code(resolved, sigs);
        // The expression tier can refer to generated implementations.
        // Only producers and their transitive helpers precede publication.
        let producers = code.iter().filter_map(|&(_, i)| {
            let f = &sigs.fns[i];
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            (decl.kind() == proverb_syntax::Kind::MacroItem
                && matches!(sigs.computation(f, decl), Some(Code::Helper)))
            .then_some(i)
        });
        if let Some(early) = Templates::closure(resolved, sigs, producers, |_| true) {
            code.retain(|&(_, i)| {
                early.contains(&i)
                    || sigs
                        .generated
                        .as_ref()
                        .is_some_and(|g| g.waiting.contains_key(&i))
            });
            for (k, slot) in code.iter_mut().enumerate() {
                slot.0 = k;
            }
        }
        code
    } else {
        Vec::new()
    };
    let mut obligations = crate::items::members::Obligations::default();
    let mut remaining = sigs.member_requests().to_vec();
    let mut found = vec![];
    let mut valid = true;
    if !code.is_empty() {
        let mut shared;
        let mut checked = producers;
        loop {
            (found, shared) = declaration_bodies(resolved, sigs, &code, &mut templates, checked);
            let failed = |k: usize| found[k].result.diags.iter().any(|(_, d)| !d.is_warning());
            if !code.iter().any(|&(k, _)| failed(k)) {
                break;
            }
            // A failed lookup may need an earlier derive. Publish only
            // implementations with a closed, independently checked producer.
            // Each pass consumes requests. A cycle cannot make progress and
            // retains its original diagnostic at the unsatisfied input.
            let mut group = std::collections::BTreeSet::new();
            let (batch, rest): (Vec<_>, Vec<_>) = remaining.into_iter().partition(|req| {
                if !matches!(
                    req.output,
                    Some(crate::items::members::Output::Trait { .. })
                ) {
                    return false;
                }
                if req.origin.0 < sigs.done_files {
                    return true;
                }
                let entry = sigs.fn_of_item[&req.entry].0 as usize;
                let Some(deps) =
                    Templates::closure(resolved, sigs, std::iter::once(entry), |_| true)
                else {
                    return false;
                };
                if deps.iter().any(|i| {
                    code.binary_search_by_key(i, |&(_, j)| j)
                        .map_or(true, failed)
                }) {
                    return false;
                }
                group.extend(deps);
                true
            });
            remaining = rest;
            if batch.is_empty() {
                break;
            }
            let mut stage = templates.clone();
            if !group.is_empty() {
                let subset: Vec<_> = code
                    .iter()
                    .copied()
                    .filter(|&(_, i)| group.contains(&i))
                    .collect();
                let inputs = shared_bodies(resolved, sigs, &subset, &mut stage, &found);
                let Some(entry) = prepare(
                    resolved, sigs, inputs, &subset, &mut found, evaluation, true,
                ) else {
                    remaining.extend(batch);
                    break;
                };
                for &(k, i) in &subset {
                    stage.insert(resolved, sigs, i, found[k].tree.as_ref(), Some(&entry));
                }
            }
            sigs.diags
                .extend(stage.check_options(resolved, sigs, &batch));
            if sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
                return None;
            }
            sigs.publish_members(
                resolved,
                &stage,
                evaluation.counts,
                batch,
                &mut obligations,
                false,
            );
            if sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
                return None;
            }
            checked = code
                .iter()
                .zip(found)
                .filter_map(|(&(_, i), f)| {
                    f.result
                        .diags
                        .iter()
                        .all(|(_, d)| d.is_warning())
                        .then_some((i, f.result))
                })
                .collect();
            templates.options = stage.options;
        }
        let ready = prepare(resolved, sigs, shared, &code, &mut found, evaluation, true);
        for &(k, i) in &code {
            templates.insert(resolved, sigs, i, found[k].tree.as_ref(), ready.as_ref());
        }
        valid = ready.is_some();
        if !valid
            && found
                .iter()
                .any(|f| f.result.diags.iter().any(|(_, d)| !d.is_warning()))
            && let Some(generated) = &mut sigs.generated
        {
            Arc::make_mut(generated).producer_failed = true;
        }
        if valid {
            // Record the exact inputs of this program before the expression
            // tier merges its own ordinary calls into the reverse graph.
            let mut inputs: Vec<_> = code
                .iter()
                .map(|&(_, i)| i)
                .chain(templates.ordinary.functions())
                .collect();
            inputs.sort_unstable();
            let mut subjects = FastMap::<_, Vec<_>>::default();
            if templates.ordinary.functions().next().is_some() {
                for request in sigs.member_requests() {
                    let entry = sigs.fn_of_item[&request.entry].0 as usize;
                    if entry >= sigs.done_fns {
                        subjects.entry(entry).or_default().push(request.subject);
                    }
                }
            }
            templates.declaring = Some(Arc::new(Declaring {
                inputs: inputs.into(),
                subjects,
            }));
        }
    }
    if valid {
        let diagnostics = templates.check_options(resolved, sigs, &remaining);
        let failed = diagnostics.iter().any(|(_, d)| !d.is_warning());
        sigs.diags.extend(diagnostics);
        if !failed {
            // Attributes are read on the subject, so checking a producer's
            // own body may succeed without needing their implementations.
            // Publish the independent inputs before evaluating a reader
            // that can reject its subject and stop the rest of the batch.
            let (inputs, remaining): (Vec<_>, Vec<_>) = remaining.into_iter().partition(|req| {
                !code.is_empty()
                    && req.origin.0 < sigs.done_files
                    && sigs.adts[&req.subject].literal
                    && matches!(
                        req.output,
                        Some(crate::items::members::Output::Trait { .. })
                    )
            });
            if !inputs.is_empty() {
                sigs.publish_members(
                    resolved,
                    &templates,
                    evaluation.counts,
                    inputs,
                    &mut obligations,
                    false,
                );
                if sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
                    return None;
                }
            }
            sigs.publish_members(
                resolved,
                &templates,
                evaluation.counts,
                remaining,
                &mut obligations,
                true,
            );
        }
    }
    Some(Early {
        templates,
        bodies: code.into_iter().map(|(_, i)| i).zip(found).collect(),
    })
}

fn declaration_code(resolved: &Resolved, sigs: &Sigs) -> Vec<(usize, usize)> {
    let code: Vec<_> = sigs
        .macro_fns
        .iter()
        .copied()
        .filter(|&i| {
            let f = &sigs.fns[i];
            sigs.computation(f, resolved.world.file(f.file).parsed.tree.node(f.node))
                .is_some()
        })
        .enumerate()
        .collect();
    code
}

fn declaration_bodies(
    resolved: &Resolved,
    sigs: &Sigs,
    code: &[(usize, usize)],
    templates: &mut Templates,
    mut producers: crate::items::Producers,
) -> (Vec<crate::Found>, Result<Vec<Shared>, Rejection>) {
    let foreign = crate::foreign::Values::new(crate::Reader::new(resolved), sigs);
    let cx = crate::body_context(crate::items::Reader::new(resolved), sigs, &foreign, true);
    let found: Vec<_> = code
        .iter()
        .map(|&(_, i)| {
            let mut result = producers
                .remove(&i)
                .unwrap_or_else(|| crate::check::check_body(&cx, &sigs.fns[i]));
            if let Some(methods) = sigs.generated.as_ref().and_then(|g| g.waiting.get(&i)) {
                let mut quoted =
                    crate::body_context(crate::items::Reader::new(resolved), sigs, &foreign, true);
                quoted.module_template = true;
                for method in methods {
                    result
                        .diags
                        .extend(crate::check::check_body(&quoted, method).diags);
                }
            }
            crate::Found::of(result)
        })
        .collect();
    let shared = shared_bodies(resolved, sigs, code, templates, &found);
    (found, shared)
}

fn shared_bodies(
    resolved: &Resolved,
    sigs: &Sigs,
    code: &[(usize, usize)],
    templates: &mut Templates,
    found: &[crate::Found],
) -> Result<Vec<Shared>, Rejection> {
    let foreign = crate::foreign::Values::new(crate::Reader::new(resolved), sigs);
    let cx = crate::body_context(crate::items::Reader::new(resolved), sigs, &foreign, true);
    ordinary::Ordinary::collect(
        resolved,
        sigs,
        code.iter()
            .map(|&(k, i)| (i, found[k].result.body.as_ref())),
    )
    .and_then(|graph| {
        templates.ordinary = graph;
        templates
            .ordinary
            .functions()
            .map(|i| {
                let f = &sigs.fns[i];
                let result = crate::check::check_body(&cx, f);
                if result.diags.iter().any(|(_, d)| !d.is_warning()) {
                    return Err(format!(
                        "{}: invalid dependency in declaration computation",
                        f.name
                    )
                    .into());
                }
                let body = result
                    .body
                    .as_ref()
                    .ok_or_else(|| format!("missing body for {}", f.name))?;
                let id = FnId(i as u32);
                let tree = crate::typed_out::shared_tree(resolved, sigs, id, Some(body), || {
                    crate::typed_out::emit_fn(resolved, sigs, body, id)
                })
                .map_err(|e| e.what.to_owned())?;
                let calls = result.callees.iter().map(|&(_, id)| id).collect();
                Ok(crate::typed_out::macro_code::Shared {
                    index: i,
                    tree,
                    calls,
                })
            })
            .collect()
    })
}

/// Freeze the checked, portable instructions before attaching a process-local
/// evaluator. The signature arena and all typed IDs are the library's.
pub(crate) fn freeze_producers(
    resolved: &Resolved,
    sigs: &mut Sigs,
    producers: crate::items::Producers,
) {
    if sigs.macro_fns.is_empty() || sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
        return;
    }
    let code = declaration_code(resolved, sigs);
    if code.is_empty() || code.len() != sigs.macro_fns.len() {
        return;
    }
    let (found, shared) =
        declaration_bodies(resolved, sigs, &code, &mut Templates::default(), producers);
    for job in &found {
        sigs.diags.extend(
            job.result
                .diags
                .iter()
                .filter(|(_, d)| !d.is_warning())
                .cloned(),
        );
    }
    if sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
        return;
    }
    let compiled =
        build_program(resolved, sigs, shared, &code, &found, false).and_then(|(mut program, _)| {
            program
                .include_primitives(resolved, sigs)
                .map_err(|e| (0, code[0].1, e))?;
            Ok(program)
        });
    match compiled {
        Ok(program) if !program.producers.is_empty() && program.entries.is_empty() => {
            sigs.library_producers = Some(Library::Built(Arc::new(program)));
            sigs.library_templates = std::mem::take(&mut sigs.macro_fns).into();
            sigs.macro_code.clear();
            sigs.code_helpers.clear();
        }
        Ok(_) => {}
        Err((_, i, err)) => {
            let f = &sigs.fns[i];
            sigs.diags.push((
                f.file,
                proverb_syntax::Diagnostic::new(
                    crate::codes::MACRO_STAGE,
                    "could not build the library producer",
                    f.name_span,
                    err.reason,
                ),
            ));
        }
    }
}

/// TypedDecl uses a named-field wire format with omitted defaults. Keep
/// it separate from the positional signature encoding. Loading a library
/// need not reconstruct any guest trees until a client asks for them.
#[derive(Clone)]
pub(crate) enum Library {
    Built(Arc<Program>),
    Stored(bytes::Bytes),
}

impl Library {
    pub(crate) fn encode(&self) -> Result<Vec<u8>, postcard::Error> {
        match self {
            Library::Built(program) => {
                serde_json::to_vec(program).map_err(|_| postcard::Error::SerdeSerCustom)
            }
            Library::Stored(bytes) => Ok(bytes.to_vec()),
        }
    }
    pub(crate) fn load(&self) -> Result<Program, serde_json::Error> {
        match self {
            Library::Built(program) => Ok((**program).clone()),
            Library::Stored(bytes) => serde_json::from_slice(bytes),
        }
    }
}

impl Sigs {
    /// Compile only the declaring roots and their checked helper closure
    /// while ordinary callers may still refer to pending output names.
    pub fn record_program(&self, resolved: &Resolved) -> Result<Program, Rejection> {
        let mut code = declaration_code(resolved, self);
        let roots = code.iter().filter_map(|&(_, i)| {
            let f = &self.fns[i];
            resolved.world.record_input(f.file, f.node).then_some(i)
        });
        let early = Templates::closure(resolved, self, roots, |_| true)
            .ok_or_else(|| "missing declaration dependency".to_string())?;
        code.retain(|&(_, i)| early.contains(&i));
        if code.is_empty() {
            return Err("no record producer was checked".to_string().into());
        }
        for (k, slot) in code.iter_mut().enumerate() {
            slot.0 = k;
        }
        let (found, shared) = declaration_bodies(
            resolved,
            self,
            &code,
            &mut Templates::default(),
            Default::default(),
        );
        for item in &found {
            if let Some((file, diagnostic)) =
                item.result.diags.iter().find(|(_, d)| !d.is_warning())
            {
                return Err(Rejection {
                    reason: "invalid record producer".into(),
                    source: Some(Box::new((file.0, diagnostic.clone()))),
                });
            }
        }
        let (mut program, _) = build_program(resolved, self, shared, &code, &found, false)
            .map_err(|(_, _, why)| why)?;
        program.include_primitives(resolved, self)?;
        Ok(program)
    }

    pub fn record_inputs(
        &self,
        resolved: &Resolved,
        request: proverb_resolve::records::Invocation,
    ) -> Result<(String, Inputs), ExpansionFailure> {
        let id = *self
            .fn_of_item
            .get(&request.entry)
            .ok_or("unknown declaration producer")?;
        let mut input = Inputs::default();
        if let Some(function) = request.function {
            let signature = &self.fns[self
                .fn_of_item
                .get(&function.target)
                .ok_or("unknown function input")?
                .0 as usize];
            let modes: Arc<[_]> = signature
                .params
                .iter()
                .map(|p| match p.mode {
                    crate::items::Mode::Val => "Value",
                    crate::items::Mode::Shr => "Ref",
                    crate::items::Mode::Mut => "RefMut",
                })
                .collect();
            input.fields = Some((
                function.parameter as u32,
                StructInput {
                    fields: modes.len() as u32,
                    modes: Some(modes),
                    name: Some(resolved.world.item(function.target).name.as_str().into()),
                    ..Default::default()
                },
            ));
            if let Some(position) = function.name {
                input.names.push((
                    position,
                    request
                        .name_argument(&resolved.world)
                        .ok_or("expected a name argument")?
                        .into(),
                ));
            }
            if let Some((position, flag)) = function.flag {
                input.constants.push((position, Scalar::Bool(flag)));
            }
        } else if let Some(subject) = request.subject {
            let declaration = self.adts.get(&subject).ok_or("unknown subject")?;
            let view = subject_view(resolved, self, declaration, true, true, true)?;
            input.fields = Some((0, view));
            input.choices = request.choices;
        } else if !self.fns[id.0 as usize].params.is_empty() {
            let name = request
                .name_argument(&resolved.world)
                .ok_or("expected a name argument")?;
            input.names.push((0, name.into()));
        }
        Ok((fn_path(resolved, self, id), input))
    }
}

/// A parameter name is computed. Bounds refer to written traits in the
/// producer's scope. Keep the two apart even when labels coincide.
pub(crate) fn parameter_fragment(
    entry: proverb_syntax::Node<'_>,
) -> Option<(proverb_syntax::Node<'_>, Vec<proverb_syntax::Node<'_>>)> {
    use proverb_syntax::Kind as K;
    let (hole, bounds) = match entry.kind() {
        K::Splice => (entry, None),
        K::GenericParam if entry.child(K::Eq).is_none() => {
            (entry.child(K::Splice)?, entry.child(K::Bounds))
        }
        _ => return None,
    };
    let mut names = Vec::new();
    if let Some(list) = bounds {
        for bound in list.children().filter(|n| !n.is_token()) {
            let path = bound.only_child()?;
            if path.kind() != K::PathType
                || path
                    .subtree()
                    .any(|n| matches!(n.kind(), K::GenericArgs | K::ValueArgs))
            {
                return None;
            }
            names.push(crate::items::last_segment(path)?);
        }
    }
    Some((crate::check::first_expr(hole)?, names))
}
