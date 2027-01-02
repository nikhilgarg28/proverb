//! Declaration quotations inside a checked computation. The syntax here
//! describes holes, never how the producer computes their values. A quoted
//! function gets the ordinary signature and body checks in its own scope.
use super::*;
use std::sync::Arc;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) enum Declaration {
    /// A whole entry is already a guest value. It has no constructor.
    Splice(u32),
    /// Inherent implementation of a record computed in this guest.
    Attach {
        file: FileId,
        node: u32,
        target: u32,
        methods: Vec<Member>,
    },
    Function(Arc<FnSig>),
    Forwarded {
        operand: Option<u32>,
        file: FileId,
        node: u32,
    },
    Record(proverb_resolve::macro_code::Record),
    Field(proverb_resolve::records::FieldSite),
    Constant {
        file: FileId,
        node: u32,
        operand: u32,
    },
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct Member {
    pub constructor: Arc<str>,
    pub declaration: Declaration,
    pub spelling: Option<Arc<str>>,
    pub name: Option<u32>,
    pub fields: Vec<u32>,
}

impl Member {
    pub(crate) fn sites(&self) -> impl Iterator<Item = &Self> {
        let children: &[Member] = match &self.declaration {
            Declaration::Attach { methods, .. } => methods,
            _ => &[],
        };
        std::iter::once(self).chain(children)
    }

    pub(crate) fn choice_operands(&self) -> &[u32] {
        match &self.declaration {
            Declaration::Record(record) => &record.choice_operands,
            _ => &[],
        }
    }
}

pub(crate) fn local(reader: &Reader<'_>, file: FileId, path: Node<'_>) -> Option<u32> {
    if path.kind() != K::PathExpr || last_args(path).is_some() {
        return None;
    }
    let Def::Local(binding) = reader.def(file, last_segment(path)?.index())? else {
        return None;
    };
    matches!(binding.kind, LocalKind::Let | LocalKind::Param).then_some(binding.decl)
}

fn operand<'r>(reader: &Reader<'_>, file: FileId, hole: Node<'r>) -> Option<Node<'r>> {
    let value = crate::check::first_expr(hole)?;
    match hole.parent()?.kind() {
        K::FieldExpr => Some(value),
        K::MacroType
            if value.kind() == K::FieldExpr
                && value.child(K::Ident)?.text(reader.text(file)) == "ty" =>
        {
            value.child(K::PathExpr)
        }
        _ => None,
    }
}

/// Give each lexical field binding one abstract type. Multiple reads of
/// the same binding share a parameter, even across different receivers.
fn capture_fields<'r>(
    reader: &Reader<'r>,
    file: FileId,
    member: Node<'r>,
    label: Option<u32>,
    params: &mut Vec<Generic>,
) -> Result<Vec<u32>, Node<'r>> {
    let mut fields = Vec::new();
    for hole in member.subtree().filter(|n| n.kind() == K::Splice) {
        if label == Some(hole.index()) {
            continue;
        }
        let value = operand(reader, file, hole).ok_or(hole)?;
        let binder = local(reader, file, value)
            .filter(|i| *i < member.index())
            .ok_or(hole)?;
        if !params.iter().any(|g| g.decl == binder) {
            params.push(Generic {
                decl: binder,
                name: format!("field type {}", params.len()),
                ..self_generic(true)
            });
        }
        fields.push(value.index());
    }
    Ok(fields)
}

/// The subject and existential scope of a checked field handle.
/// Keep the hidden parameter abstract until the actual field is selected.
pub(crate) fn field_scope(
    world: &proverb_resolve::World,
    view: &crate::ty::View<'_>,
    ty: Ty,
) -> Option<(Ty, Ty, List)> {
    let (field, args, payload, binders) = witness_scope(world, view, ty)?;
    let [subject, field_ty] = view.list(args) else {
        return None;
    };
    (world.is_lang(field, "macros.field_of")
        && matches!(view.kind(*field_ty), Kind::BoundVar(0, 0)))
    .then_some((*subject, payload, binders))
}

pub(crate) fn expression_scope(
    world: &proverb_resolve::World,
    view: &crate::ty::View<'_>,
    ty: Ty,
) -> Option<(Ty, List, bool)> {
    let (expr, args, payload, binders) = witness_scope(world, view, ty)?;
    let [index] = view.list(args) else {
        return None;
    };
    let snapshot = match view.kind(*index) {
        Kind::BoundVar(0, 0) => false,
        Kind::Std(Std::Snap, inner) if matches!(view.list(inner), [t] if matches!(view.kind(*t), Kind::BoundVar(0, 0))) => {
            true
        }
        _ => return None,
    };
    world
        .is_lang(expr, "macros.expr")
        .then_some((payload, binders, snapshot))
}

fn witness_scope(
    world: &proverb_resolve::World,
    view: &crate::ty::View<'_>,
    ty: Ty,
) -> Option<(ItemId, List, Ty, List)> {
    let Kind::Adt(marker, params) = view.kind(ty) else {
        return None;
    };
    if !world.is_lang(marker, "macros.some") {
        return None;
    }
    let [payload] = view.list(params) else {
        return None;
    };
    let Kind::Any(binders, witness) = view.kind(*payload) else {
        return None;
    };
    let Kind::Adt(field, args) = view.kind(witness) else {
        return None;
    };
    if !matches!(view.list(binders), [_]) {
        return None;
    }
    Some((field, args, *payload, binders))
}

#[derive(Default)]
pub(crate) struct WitnessBounds {
    pub discard: bool,
    pub copy: bool,
    pub traits: Vec<ItemId>,
}

/// Decode the same checked witness for an abstract method and for
/// the primitive that records its obligation during guest evaluation.
pub(crate) fn field_evidence(
    world: &proverb_resolve::World,
    view: &crate::ty::View<'_>,
    ty: Ty,
) -> Option<(Ty, WitnessBounds)> {
    let (subject, _, binders) = field_scope(world, view, ty)?;
    Some((subject, witness_evidence(view, binders)?))
}

pub(crate) fn witness_evidence(view: &crate::ty::View<'_>, binders: List) -> Option<WitnessBounds> {
    let [hidden] = view.list(binders) else {
        return None;
    };
    let Kind::Hidden(entries, flags) = view.kind(*hidden) else {
        return None;
    };
    let mut traits = Vec::new();
    for &entry in view.list(entries) {
        let Kind::Trait(id, args) = view.kind(entry) else {
            return None;
        };
        if !view.list(args).is_empty() {
            return None;
        }
        traits.push(id);
    }
    Some(WitnessBounds {
        discard: flags & HIDDEN_LINEAR == 0,
        copy: flags & crate::ty::HIDDEN_COPY != 0,
        traits,
    })
}

/// The quotation already has its slots, so the producer can be checked
/// independently of the quoted method. Only checked binding types supply
/// bounds. The selected field ordinal remains a guest value.
pub(super) fn bind_captures(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    methods: &mut [FnSig],
    body: &crate::check::Body,
) {
    for method in methods {
        for (slot, parameter) in method.generics.iter_mut().enumerate().skip(1) {
            let Some(local) = body.locals.get(&parameter.decl) else {
                continue;
            };
            let view = crate::ty::View {
                global: &sigs.interner,
                local: &body.local,
            };
            let Some((
                subject,
                WitnessBounds {
                    discard,
                    copy,
                    traits,
                },
            )) = field_evidence(reader.std(), &view, local.ty)
            else {
                continue;
            };
            // The helper may have been instantiated at a different S.
            // Only a witness for the actual subject authorizes a projection.
            if !matches!(view.kind(subject), Kind::Param(0)) {
                sigs.diags.push((
                    method.file,
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        "field witness belongs to another subject",
                        reader.node(method.file, parameter.decl).span(),
                        "use a field witness for the subject of this implementation",
                    ),
                ));
                continue;
            }
            parameter.maybe_linear = !discard;
            parameter.copy = copy;
            let receiver = sigs.interner.mk(Kind::Param(slot as u32));
            method
                .bounds
                .extend(traits.into_iter().map(|interface| TraitApplication {
                    interface,
                    receiver,
                    arguments: vec![],
                }));
        }
    }
}

/// A trait fixes all method signatures before evaluation. Only the bodies
/// may capture operands, so keep the extra generic slots private to the
/// abstract body check.
pub(super) fn captures<'r>(
    reader: &Reader<'r>,
    methods: &mut [FnSig],
    site: &str,
) -> Result<Vec<Member>, Node<'r>> {
    let mut result = Vec::new();
    for method in methods {
        let node = reader.node(method.file, method.node);
        let fields = capture_fields(reader, method.file, node, None, &mut method.generics)?;
        method.inherited_generics = method.generics.len();
        method.logical_tys.resize(method.generics.len(), None);
        result.push(Member {
            constructor: format!("{site}::{}", method.name).into(),
            spelling: Some(method.name.as_str().into()),
            name: None,
            declaration: Declaration::Function(Arc::new(method.clone())),
            fields,
        });
    }
    Ok(result)
}

pub(super) fn receiver_generic<'r>(reader: &Reader<'r>, file: FileId, member: Node<'r>) -> Generic {
    let mut this = self_generic(true);
    // Only a trait named on the receiver's own quote supplies
    // a bound. Spliced choices are opaque at definition time.
    if let Some(record) = member
        .parent()
        .and_then(|list| list.parent())
        .filter(|item| item.kind() == K::ImplItem)
        .and_then(|item| item.child(K::MacroType))
        .and_then(|ty| ty.child(K::Splice))
        .and_then(|hole| operand(reader, file, hole))
        .and_then(|path| declaring::quoted_local(reader, file, path))
        .and_then(|quote| quote.child(K::StructItem))
    {
        this.bound_nodes = record
            .children()
            .filter(|n| n.kind() == K::Bounds)
            .flat_map(|list| list.children())
            .filter(|b| b.kind() == K::Bound && b.child(K::PathType).is_some())
            .map(|b| b.index())
            .collect();
    }
    this
}

fn collect_one<'r>(
    reader: &Reader<'r>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    owner: Node<'r>,
    member: Node<'r>,
    constructor: Arc<str>,
) -> Result<(Member, Option<FnSig>), Node<'r>> {
    if member.kind() == K::Splice {
        let operand = crate::check::first_expr(member).ok_or(member)?;
        return Ok((
            Member {
                constructor,
                declaration: Declaration::Splice(operand.index()),
                spelling: None,
                name: None,
                fields: Vec::new(),
            },
            None,
        ));
    }
    let label = member
        .children()
        .take_while(|n| n.kind() != K::Colon)
        .find(|n| n.kind() == K::Splice);
    let name = label
        .map(|n| crate::check::first_expr(n).ok_or(n))
        .transpose()?
        .map(|n| n.index());
    let spelling = member
        .child(K::Ident)
        .map(|n| Arc::from(n.text(reader.text(file))));
    if name.is_some() == spelling.is_some() {
        return Err(member);
    }
    if member.kind() == K::ConstItem {
        let ty = member.child(K::PathType).ok_or(member)?;
        let value = member
            .children()
            .skip_while(|n| n.kind() != K::Eq)
            .find(|n| !n.is_token())
            .ok_or(member)?;
        if !ty
            .only_child()
            .is_some_and(|seg| seg.kind() == K::PathSeg && seg.only_child().is_some())
            || !matches!(last_segment(ty).and_then(|id| reader.def(file, id.index())),
                Some(Def::Builtin(i)) if BUILTIN[i as usize].0 == "usize")
            || value.kind() != K::Splice
            || member
                .child(K::Vis)
                .is_some_and(|v| v.child(K::LParen).is_some())
            || member
                .children()
                .any(|n| !n.is_token() && !matches!(n.kind(), K::PathType | K::Splice | K::Vis))
        {
            return Err(member);
        }
        let operand = crate::check::first_expr(value).ok_or(value)?.index();
        return Ok((
            Member {
                constructor,
                declaration: Declaration::Constant {
                    file,
                    node: member.index(),
                    operand,
                },
                spelling,
                name,
                fields: Vec::new(),
            },
            None,
        ));
    }
    if matches!(member.kind(), K::Field | K::Variant) {
        // The module header pass checks entry quotations. Helpers
        // also need this guarantee even if no caller selects the field.
        if owner.kind() == K::FnItem {
            declaring::check_field_constructors(reader, sigs, file, member);
        }
        for token in member.subtree().filter(|n| n.kind() == K::Ident) {
            reader.def(file, token.index());
        }
        let (site, hole) =
            proverb_resolve::records::FieldSite::check(reader.unrecorded(), file, member)
                .ok_or(member)?;
        let value = hole
            .map(|hole| operand(reader, file, hole).ok_or(hole))
            .transpose()?;
        return Ok((
            Member {
                constructor,
                declaration: Declaration::Field(site),
                spelling,
                name,
                fields: value.into_iter().map(|n| n.index()).collect(),
            },
            None,
        ));
    }
    if matches!(member.kind(), K::StructItem | K::EnumItem) {
        // Record the resolved name reads made by the layout checker.
        for token in owner
            .children()
            .filter(|n| n.kind() == K::Params)
            .chain([member])
            .flat_map(|n| n.subtree())
            .filter(|n| n.kind() == K::Ident)
        {
            reader.def(file, token.index());
        }
        let record =
            proverb_resolve::macro_code::Record::check(reader.unrecorded(), file, owner, member)
                .ok_or(member)?;
        return Ok((
            Member {
                constructor,
                declaration: Declaration::Record(record),
                spelling,
                name,
                fields: member
                    .child(K::FieldList)
                    .or_else(|| member.child(K::VariantList))
                    .into_iter()
                    .flat_map(|list| list.children())
                    .filter(|n| n.kind() == K::Splice)
                    .map(|n| crate::check::first_expr(n).map(|e| e.index()).ok_or(n))
                    .collect::<Result<_, _>>()?,
            },
            None,
        ));
    }
    if member.kind() != K::FnItem
        || member.child(K::Block).is_none()
        || member
            .children()
            .any(|n| matches!(n.kind(), K::Logic | K::Extern | K::TrustedNote | K::Attr))
    {
        return Err(member);
    }
    if reader.std().record_input(file, owner.index())
        && owner.child(K::Params).is_some_and(|ps| {
            ps.children().any(|p| {
                p.child(K::PathType)
                    .is_some_and(|ty| declaring::marker(reader, file, ty, "macros.fn"))
            })
        })
    {
        let operand = if member
            .child(K::Params)
            .is_some_and(|ps| ps.child(K::Splice).is_some())
        {
            None
        } else {
            let mut holes = member
                .child(K::Block)
                .unwrap()
                .subtree()
                .filter(|n| n.kind() == K::Splice);
            let value = holes
                .next()
                .map(|hole| crate::check::first_expr(hole).ok_or(hole))
                .transpose()?;
            if let Some(extra) = holes.next() {
                return Err(extra);
            }
            value.map(|n| n.index())
        };
        // The declaring pass checks this body with an abstract result.
        return Ok((
            Member {
                constructor,
                declaration: Declaration::Forwarded {
                    operand,
                    file,
                    node: member.index(),
                },
                spelling,
                name,
                fields: Vec::new(),
            },
            None,
        ));
    }
    // The written implementation binds Self to the producer's subject,
    // including its bounds, even for methods with no receiver. A standalone
    // Items fragment has only the independent receiver it declares.
    let mut params = Vec::new();
    let receiver = if member
        .parent()
        .and_then(|n| n.parent())
        .is_some_and(|n| n.kind() == K::ImplItem && n.child(K::MacroType).is_none())
    {
        params = read_generics(reader, file, owner, &[]);
        let [subject] = params.as_slice() else {
            return Err(member);
        };
        if subject.kind != GenericKind::Type {
            return Err(member);
        }
        Some(sigs.interner.mk(Kind::Param(0)))
    } else {
        member
            .child(K::Params)
            .and_then(|n| n.child(K::SelfParam))
            .map(|_| {
                params.push(receiver_generic(reader, file, member));
                sigs.interner.mk(Kind::Param(0))
            })
    };
    let fields = capture_fields(reader, file, member, label.map(|n| n.index()), &mut params)?;
    let f = function_signature(
        reader, sigs, aliases, file, member, &params, receiver, None, None, None,
    );
    Ok((
        Member {
            constructor,
            declaration: Declaration::Function(Arc::new(f.clone())),
            spelling,
            name,
            fields,
        },
        Some(f),
    ))
}

fn attachment<'r>(
    reader: &Reader<'r>,
    file: FileId,
    member: Node<'r>,
    constructor: Arc<str>,
    mut collect: impl FnMut(Node<'r>) -> Result<Member, Node<'r>>,
) -> Result<Member, Node<'r>> {
    let mut parts = member.children().filter(|n| !n.is_token());
    let ty = parts
        .next()
        .filter(|n| n.kind() == K::MacroType)
        .ok_or(member)?;
    let list = parts
        .next()
        .filter(|n| n.kind() == K::ItemList)
        .ok_or(member)?;
    if parts.next().is_some() || member.child(K::For).is_some() {
        return Err(member);
    }
    let target = operand(reader, file, ty.child(K::Splice).ok_or(ty)?).ok_or(ty)?;
    let mut methods = Vec::new();
    for entry in list.children().filter(|n| !n.is_token()) {
        if !matches!(entry.kind(), K::FnItem | K::Splice) {
            return Err(entry);
        }
        methods.push(collect(entry)?);
    }
    Ok(Member {
        constructor,
        declaration: Declaration::Attach {
            file,
            node: member.index(),
            target: target.index(),
            methods,
        },
        spelling: None,
        name: None,
        fields: vec![],
    })
}

/// Only computation helpers are eligible. Fixed module generators and
/// reserved implementation headers already have their own declaration pass.
pub(super) fn collect(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    functions: &mut Vec<FnSig>,
) {
    for i in 0..sigs.macro_fns.len() {
        let ordinal = sigs.macro_fns[i];
        let f = &sigs.fns[ordinal];
        let file = f.file;
        let decl = reader.node(file, f.node);
        if sigs.computation(f, decl).is_none() {
            continue;
        }
        let Some(body) = decl.child(K::Block) else {
            continue;
        };
        let path = std::cell::OnceCell::new();
        for quote in body.subtree().filter(|n| n.kind() == K::TemplateExpr) {
            // A fill has the same checked template inside its braces.
            let attaches = quote
                .children()
                .any(|item| item.kind() == K::ImplItem && item.child(K::MacroType).is_some());
            let list = if attaches {
                quote
            } else {
                written_methods(quote)
                    .or_else(|| quote.child(K::ItemList))
                    .unwrap_or(quote)
            };
            if !attaches
                && list.child(K::FnItem).is_none()
                && list.child(K::Variant).is_none()
                && list.child(K::EnumItem).is_none()
                && list.child(K::Field).is_none()
                && list.child(K::StructItem).is_none()
                && list.child(K::ConstItem).is_none()
            {
                // An empty branch still has a known fragment category.
                if list.kind() == K::ItemList && list.children().all(|c| c.is_token()) {
                    sigs.record_members(file, quote.index(), Vec::new());
                }
                continue;
            }
            let path = path.get_or_init(|| {
                crate::typed_out::fn_path(reader.unrecorded(), sigs, FnId(ordinal as u32))
            });
            let mut items = Vec::new();
            for member in list.children().filter(|n| !n.is_token()) {
                let key = |n: Node<'_>| format!("{path}::$member{}", n.index()).into();
                let mut entry = |node| {
                    let (item, signature) =
                        collect_one(reader, sigs, aliases, file, decl, node, key(node))?;
                    functions.extend(signature);
                    Ok(item)
                };
                let collected = if member.kind() == K::ImplItem && attaches {
                    attachment(reader, file, member, key(member), entry)
                } else {
                    entry(member)
                };
                match collected {
                    Ok(item) => items.push(item),
                    Err(bad) => {
                        sigs.diags.push((
                            file,
                            Diagnostic::new(
                                codes::MACRO_STAGE,
                                "unsupported declaration operand",
                                bad.span(),
                                "expected a function, a name or a field handle",
                            ),
                        ));
                        items.clear();
                        break;
                    }
                }
            }
            if !items.is_empty() {
                sigs.record_members(file, quote.index(), items);
            }
        }
    }
}

/// A list of written functions needs the same definition checks as
/// a list assembled from Items. Leave computed bodies and trait methods
/// to the passes which supply their binders and evidence.
fn written_methods(quote: Node<'_>) -> Option<Node<'_>> {
    let imp = quote.child(K::ImplItem)?;
    let list = imp.child(K::ItemList)?;
    if imp.child(K::For).is_some()
        || imp.child(K::Generics).is_some()
        || imp.child(K::WhereClause).is_some()
        || list.child(K::FnItem).is_none()
        || list.subtree().any(|n| n.kind() == K::Splice)
        || !list
            .children()
            .filter(|n| !n.is_token())
            .all(|n| n.kind() == K::FnItem)
    {
        return None;
    }
    Some(list)
}

/// A written empty list is a complete quotation with zero holes. A
/// repetition or a splice supplies one checked Items value instead.
pub(super) fn list_body(quote: Node<'_>) -> Option<generated::MethodBody> {
    let list = quote.child(K::ImplItem)?.child(K::ItemList)?;
    let mut children = list.children().filter(|n| !n.is_token());
    match (children.next(), children.next()) {
        (None, None) => Some(generated::MethodBody::Methods(0)),
        _ if written_methods(quote).is_some() => Some(generated::MethodBody::Methods(0)),
        (Some(hole), None) if hole.kind() == K::Splice => Some(generated::MethodBody::Members),
        _ => None,
    }
}

pub(super) type MemberSites = Arc<[(Arc<str>, FileId, u32)]>;

/// The implementation returned by the program must originate in a
/// checked quotation of this producer. Only the guest chooses which one.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) enum Output {
    Members {
        sites: MemberSites,
    },
    Trait {
        interface: ItemId,
        sites: MemberSites,
    },
}

#[derive(Clone)]
pub(crate) struct Request {
    pub subject: ItemId,
    pub entry: ItemId,
    pub file: FileId,
    pub bound: u32,
    /// The requesting producer's package decides which guest image runs.
    /// Selected methods independently record their quotation's file.
    pub origin: FileId,
    // Fixed headers are already reserved. Their producer still needs
    // its checked inputs, but no member list remains to publish.
    pub output: Option<Output>,
    pub count_method: Option<FnId>,
}

// These are obligations of the assembled package, not inputs to the
// producer. In particular two derived methods may require one another.
#[derive(Default)]
pub(crate) struct Obligations {
    subjects: Vec<(FnId, ItemId, FileId, Span, Option<ImplId>)>,
    requirements: Vec<(
        ImplId,
        ItemId,
        ItemId,
        FileId,
        Span,
        Arc<crate::typed_out::macro_code::Implementation>,
    )>,
}

struct Concrete {
    binding: generated::Binding,
    signature: Option<FnSig>,
}

fn concrete(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    request: &Request,
    ty: Ty,
    member: &Member,
    selected: &crate::typed_out::macro_code::SelectedMember,
    written: bool,
) -> Option<Concrete> {
    let Declaration::Function(f) = &member.declaration else {
        return None;
    };
    if f.generics.len() != f.inherited_generics || selected.fields.len() != member.fields.len() {
        return None;
    }
    let mut selectors = Vec::new();
    let mut arguments = FastMap::default();
    let declaration = &sigs.adts[&request.subject];
    for (&value, &index) in member.fields.iter().zip(&selected.fields) {
        let value = reader.node(f.file, value);
        let binding = local(reader, f.file, value)?;
        let index = index as usize;
        let field = declaration.fields.get(index)?;
        if field.logical
            || reader.listed_in_spec(request.subject, &field.name) == Some(false)
            || arguments
                .insert(binding, index)
                .is_some_and(|prev| prev != index)
        {
            return None;
        }
        if let Some(hole) = value.parent().filter(|p| p.kind() == K::Splice) {
            let projection = hole.parent()?;
            if projection.kind() != K::FieldExpr {
                return None;
            }
            selectors.push((projection.index(), index));
        }
    }
    let binding = generated::Binding {
        selected: selected.clone(),
        selectors,
    };
    if written {
        // implementation_with supplies the declared signature at Self.
        return Some(Concrete {
            binding,
            signature: None,
        });
    }
    let mut f = (**f).clone();
    let types = f
        .generics
        .iter()
        .map(|p| {
            if p.decl == u32::MAX {
                Some(ty)
            } else {
                Some(declaration.fields[*arguments.get(&p.decl)?].ty)
            }
        })
        .collect::<Option<Vec<_>>>()?;
    f.map_types(&mut |t| sigs.interner.subst(t, &types));
    f.name = selected.name.to_string();
    f.visibility_file = request.file;
    f.self_ty = Some(ty);
    Some(Concrete {
        binding,
        signature: Some(f),
    })
}

/// The evidence query can fail before it has an answer. Keep that case
/// separate from an actual missing implementation, even for unused witnesses.
enum FieldCheck<'a> {
    Met,
    Missing(&'a str),
    Unsupported(&'a str),
}

pub(crate) fn field_discard(sigs: &Sigs, owner: Option<ImplId>, ty: Ty) -> bool {
    if let Kind::Param(slot) = sigs.interner.global_kind(ty) {
        return owner
            .and_then(|id| sigs.impls[id.0 as usize].generics.get(slot as usize))
            .is_some_and(|g| !g.maybe_linear);
    }
    crate::not_discard(sigs, ty) == Some(false)
}

fn check_field<'a>(
    owner: Option<ImplId>,
    reader: &Reader<'a>,
    sigs: &Sigs,
    ty: Ty,
    site: &crate::typed_out::macro_code::RequirementSite,
) -> FieldCheck<'a> {
    if site.copy {
        let scope = crate::Scope {
            let_hidden: &[],
            generics: owner.map_or(&[], |id| &sigs.impls[id.0 as usize].generics),
            projected: &[],
            equalities: &[],
        };
        if !crate::is_copy(
            crate::ty::Types::new(&sigs.interner).view(),
            sigs,
            scope,
            ty,
        ) {
            return FieldCheck::Missing("Copy");
        }
    }
    if site.discard && !field_discard(sigs, owner, ty) {
        return FieldCheck::Missing("Discard");
    }
    for &interface in &site.traits {
        if let Some(owner) = owner
            && let imp = &sigs.impls[owner.0 as usize]
            && !imp.generics.is_empty()
        {
            let mut store = crate::ty::Types::new(&sigs.interner);
            if crate::founded::projection_evidence(
                sigs,
                &mut store,
                Some(owner),
                &imp.bounds,
                interface,
                &[ty],
            )
            .is_none()
            {
                return FieldCheck::Missing(&reader.item(interface).name);
            }
            continue;
        }
        let goal = TraitApplication {
            interface,
            receiver: ty,
            arguments: vec![],
        };
        match crate::queries::ground_requirement(reader, sigs, &sigs.interner, &goal) {
            Ok(true) => {}
            Ok(false) => return FieldCheck::Missing(&reader.item(interface).name),
            Err(_) => return FieldCheck::Unsupported(&reader.item(interface).name),
        }
    }
    FieldCheck::Met
}

pub(crate) struct RequiredMember<'a> {
    pub name: std::borrow::Cow<'a, str>,
    pub ty: Ty,
    pub span: Span,
}

/// Requirements on a bound expression carry no type from guest execution.
pub(crate) fn required_member<'a>(
    adt: &'a AdtSig,
    request: &proverb_resolve::records::FieldRequirement,
    visible: impl FnOnce(&str) -> bool,
) -> Option<RequiredMember<'a>> {
    let i = request.field as usize;
    if let Some(origin) = &request.payload {
        let v = adt.variants.get(origin.variant as usize)?;
        if adt.kind != AdtKind::Enum || v.unlisted || v.payload.len() != origin.arity as usize {
            return None;
        }
        return Some(RequiredMember {
            name: format!("{}.{}", v.name, i).into(),
            ty: *v.payload.get(i)?,
            span: v.span,
        });
    }
    let field = adt.fields.get(i)?;
    (!field.logical && visible(&field.name)).then(|| RequiredMember {
        name: field.name.as_str().into(),
        ty: field.ty,
        span: field.span,
    })
}

impl Sigs {
    /// Calls with discarded results still contribute effects. Check after
    /// the full implementation batch, without granting any method evidence.
    pub(crate) fn check_record_demands(&mut self, reader: &Reader<'_>) {
        let world = &reader.unrecorded().world;
        let mut demands = world.record_demands().collect::<Vec<_>>();
        if demands.is_empty() || self.diags.iter().any(|(_, d)| !d.is_warning()) {
            return;
        }
        demands.sort_by_key(|d| (d.request.file.0, d.request.bound));
        for demand in demands {
            let req = demand.request;
            let at = reader.node(req.file, req.bound).span();
            let key = if let Some(name) = &demand.record {
                world
                    .module(world.file(req.file).module)
                    .names
                    .get(name.as_ref())
                    .and_then(|ids| {
                        ids.iter().copied().find(|&id| {
                            let item = world.item(id);
                            item.file == req.file
                                && world.module_output(req.file, item.name_span)
                                && self.adts.contains_key(&id)
                        })
                    })
            } else {
                req.subject
            };
            let field = &demand.requirement;
            let Some((adt, slot)) = key
                .and_then(|id| self.adts.get(&id))
                .and_then(|adt| Some((adt, adt.fields.get(field.field as usize)?)))
            else {
                self.diags.push((
                    req.file,
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        "invalid field requirement",
                        at,
                        "expected a field of the evaluated subject",
                    ),
                ));
                continue;
            };
            let message = match check_field(None, reader, self, slot.ty, &field.site) {
                FieldCheck::Met => continue,
                FieldCheck::Missing(name) => {
                    let ty = crate::show_in(reader, &self.interner, &adt.generics, slot.ty);
                    format!("{ty} does not implement {name}")
                }
                FieldCheck::Unsupported(name) => {
                    format!("cannot resolve field requirement for {name}")
                }
            };
            let mut d = Diagnostic::new(
                codes::MACRO_STAGE,
                message,
                at,
                format!(
                    "field `{}` of `{}` is required by this call",
                    slot.name, adt.name
                ),
            );
            if let Some(text) = &field.message {
                d = d.note(text.clone());
            }
            self.diags.push((req.file, d));
        }
    }

    /// Join evaluated names and scalar bodies to this revision's
    /// checked declaration quotations.
    /// A list with a method or unknown constructor cannot publish a prefix.
    pub fn record_outputs(
        &self,
        resolved: &proverb_resolve::Resolved,
        selected: &[crate::typed_out::macro_code::SelectedMember],
    ) -> Option<Vec<proverb_resolve::records::NamedDeclaration>> {
        use proverb_resolve::records::{NamedDeclaration, NamedMethod};
        let sites: FastMap<_, _> = self
            .member_sites()
            .map(|m| (m.constructor.as_ref(), m))
            .collect();
        // Reuse the same checked declaration and definition-site bindings
        // for free functions and methods nested inside implementations.
        let function = |method: &crate::typed_out::macro_code::SelectedMember| {
            let site = sites.get(method.site.as_ref())?;
            let Declaration::Function(f) = &site.declaration else {
                return None;
            };
            if method.constant.is_some()
                || !method.choices.is_empty()
                || method.captures.len() != site.fields.len()
                || !method.fields.is_empty()
                || method.receiver.is_some()
                || !method.lists.is_empty()
                || site.spelling.as_ref().is_some_and(|s| s != &method.name)
            {
                return None;
            }
            NamedMethod::checked(
                resolved,
                f.file,
                f.node,
                method.name.clone(),
                &method.captures,
            )
        };
        selected
            .iter()
            .map(|item| {
                if item.trait_body {
                    let target = selected.get(item.receiver?)?;
                    if item.name != target.name
                        || !matches!(
                            sites.get(target.site.as_ref())?.declaration,
                            Declaration::Record(_)
                        )
                    {
                        return None;
                    }
                    return Some(NamedDeclaration::Trait {
                        name: item.name.clone(),
                        site: item.site.clone(),
                    });
                }
                let site = sites.get(item.site.as_ref())?;
                if let Some(index) = item.receiver {
                    let Declaration::Attach { file, node, .. } = &site.declaration else {
                        return None;
                    };
                    let target = selected.get(index)?;
                    let Declaration::Record(receiver) =
                        &sites.get(target.site.as_ref())?.declaration
                    else {
                        return None;
                    };
                    if target.name != item.name
                        || item.constant.is_some()
                        || !item.choices.is_empty()
                        || !item.fields.is_empty()
                    {
                        return None;
                    }
                    let [methods] = item.lists.as_slice() else {
                        return None;
                    };
                    let methods = methods.iter().map(function).collect::<Option<_>>()?;
                    return Some(NamedDeclaration::Inherent {
                        file: *file,
                        node: *node,
                        receiver: receiver.node,
                        name: item.name.clone(),
                        methods,
                    });
                }
                if let Declaration::Forwarded {
                    file,
                    node,
                    operand,
                } = site.declaration
                {
                    if operand.is_some() != item.constant.is_some() {
                        return None;
                    }
                    return Some(NamedDeclaration::Forwarded {
                        constant: item.constant,
                        file,
                        node,
                        name: item.name.clone(),
                    });
                }
                if let Declaration::Function(f) = &site.declaration {
                    if f.receiver.is_some() {
                        return None;
                    }
                    return function(item).map(NamedDeclaration::Function);
                }
                let record = match (&site.declaration, item.constant) {
                    (Declaration::Record(record), None) => record.clone(),
                    (Declaration::Constant { file, node, .. }, Some(_)) => {
                        proverb_resolve::macro_code::Record {
                            file: *file,
                            node: *node,
                            field_paths: vec![],
                            derives: vec![],
                            choice_operands: vec![],
                        }
                    }
                    _ => return None,
                };
                if !item.fields.is_empty()
                    || site.spelling.as_ref().is_some_and(|s| s != &item.name)
                {
                    return None;
                }
                if site.choice_operands().len() != item.choices.len()
                    || site.fields.len() != item.lists.len()
                {
                    return None;
                }
                let lists = item
                    .lists
                    .iter()
                    .map(|list| {
                        list.iter()
                            .map(|slot| {
                                let site = sites.get(slot.site.as_ref())?;
                                let Declaration::Field(field) = &site.declaration else {
                                    return None;
                                };
                                if slot.fields.len() != site.fields.len() {
                                    return None;
                                }
                                let input = slot.fields.first().copied();
                                if slot.constant.is_some()
                                    || !slot.lists.is_empty()
                                    || site.spelling.as_ref().is_some_and(|s| s != &slot.name)
                                {
                                    return None;
                                }
                                Some((field.clone(), slot.name.clone(), input))
                            })
                            .collect::<Option<Vec<_>>>()
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(NamedDeclaration::Value((
                    record,
                    item.name.clone(),
                    item.constant,
                    lists,
                    item.choices.clone(),
                )))
            })
            .collect()
    }

    /// Evaluation finishes before indexing. Each declaration binds every
    /// projection independently, including when several functions share
    /// a quote or the same method mentions several fields.
    pub(crate) fn publish_members(
        &mut self,
        resolved: &Resolved,
        templates: &crate::templates::Templates,
        counts: &crate::templates::Counts,
        requests: Vec<Request>,
        obligations: &mut Obligations,
        complete: bool,
    ) {
        use crate::typed_out::macro_code::EvaluatedBody;
        let reader = Reader::new(resolved);
        let sites: FastMap<_, _> = self
            .member_sites()
            .map(|m| (m.constructor.clone(), m.clone()))
            .collect();
        let mut batches = Vec::new();
        let Obligations {
            subjects,
            requirements,
        } = obligations;
        let mut names = proverb_syntax::hash::FastSet::default();
        for req in requests {
            let subject = req.subject;
            let bound = reader.node(req.file, req.bound);
            let path = crate::typed_out::fn_path(resolved, self, self.fn_of_item[&req.entry]);
            let output = if req.output.is_some() {
                templates.implementation(resolved, self, &path, &self.adts[&subject], counts)
            } else {
                // The reserved method will place the same cached result later.
                templates.evaluate(resolved, self, &path, &self.adts[&subject], counts)
            };
            let error = |reason: String| {
                (
                    req.file,
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        "could not generate the member list",
                        bound.span(),
                        reason,
                    ),
                )
            };
            let result = match output {
                Ok(value) => value,
                Err(proverb_typed::place::ExpansionFailure {
                    argument: Some(slot),
                    reason,
                }) => {
                    // The evaluator caches the input index, never a source span.
                    // Resolve the current subject and request after cache lookup.
                    let item = reader.item(subject);
                    let producer = &reader.item(req.entry).name;
                    let at = match slot {
                        0 => item.name_span,
                        slot => match self.adts[&subject].fields.get((slot - 1) as usize) {
                            Some(field) => field.span,
                            None => {
                                self.diags.push(error("invalid field origin".into()));
                                return;
                            }
                        },
                    };
                    let d = Diagnostic::new(
                        codes::MACRO_STAGE,
                        reason,
                        at,
                        format!("rejected by macro `{producer}`"),
                    );
                    let d = if item.file == req.file {
                        d.also(bound.span(), "requested here")
                    } else {
                        d.related(
                            &resolved.world.file(req.file).source(),
                            bound.span(),
                            "requested here",
                        )
                    };
                    self.diags.push((item.file, d));
                    return;
                }
                Err(why) => {
                    self.diags.push(error(why.reason));
                    return;
                }
            };
            // Subject bounds are obligations of a successful use, even
            // when no members or field requirements were produced.
            let entry = self.fn_of_item[&req.entry];
            if req.output.is_none() && !self.fns[entry.0 as usize].bounds.is_empty() {
                subjects.push((entry, subject, req.file, bound.span(), None));
            }
            if let Some(method) = req.count_method {
                let ret = self.fns[method.0 as usize].ret;
                let (Kind::Array(elem, _), Some(count)) =
                    (self.interner.global_kind(ret), result.result_count)
                else {
                    self.diags
                        .push(error("missing computed array length".into()));
                    return;
                };
                let len = self.interner.mk(Kind::Numeral(count));
                self.fns[method.0 as usize].ret = self.interner.mk(Kind::Array(elem, len));
            }
            let Some(publication) = &req.output else {
                continue;
            };
            let items = match &result.body {
                EvaluatedBody::Members(items) => items.as_slice(),
                EvaluatedBody::Expression(_)
                    if matches!(publication, Output::Trait { .. })
                        && self
                            .impl_site(self.fn_of_item[&req.entry], &result.constructor)
                            .is_some() =>
                {
                    &[]
                }
                _ => {
                    self.diags
                        .push(error("expected an implementation with members".into()));
                    return;
                }
            };
            let implementation = match publication {
                Output::Members { sites } | Output::Trait { sites, .. } => sites
                    .iter()
                    .find(|(name, _, _)| *name == result.constructor)
                    .map(|(_, file, site)| (*file, *site)),
            };
            let Some((origin, implementation)) = implementation else {
                self.diags.push(error(
                    "implementation comes from a different declaration".into(),
                ));
                return;
            };
            let is_trait = matches!(publication, Output::Trait { .. });
            let Some(quote) = reader.node(origin, implementation).parent() else {
                self.diags
                    .push(error("missing implementation quotation".into()));
                return;
            };
            let written = is_trait || written_methods(quote).is_some();
            if written {
                let expected = self.member_quote(origin, quote.index()).unwrap_or_default();
                if expected.len() != items.len()
                    || expected.iter().zip(items).any(|(member, item)| {
                        member.constructor != item.site
                            || member.spelling.as_ref() != Some(&item.name)
                    })
                {
                    self.diags.push(error(
                        "the result does not belong to this implementation".into(),
                    ));
                    return;
                }
            }
            let adt = &self.adts[&subject];
            let mut generics = adt.generics.clone();
            let mut inherited = vec![];
            if !is_trait && !written && result.parameters.is_none() {
                // An inherent member list projects fields of Self. Reuse
                // the receiver's binders, including array lengths.
                if !adt.equalities.is_empty()
                    || generics.iter().any(|g| {
                        !matches!(g.kind, GenericKind::Type | GenericKind::Const) || g.logical
                    })
                {
                    self.diags
                        .push(error("expected runtime type or const parameters".into()));
                    return;
                }
                inherited.clone_from(&adt.bounds);
                // The declaration nodes belong to the subject file. The
                // producer has one implicit binder site for the whole list.
                for g in &mut generics {
                    g.decl = implementation;
                    g.bound_nodes.clear();
                    g.default = None;
                }
            } else if !generics.is_empty() || result.parameters.is_some() {
                let Some(params) = &result.parameters else {
                    self.diags.push(error(
                        "a generic subject needs an implementation parameter list".into(),
                    ));
                    return;
                };
                if !is_trait
                    || !matches!(result.body, EvaluatedBody::Expression(_))
                    || !adt.equalities.is_empty()
                    || params.len() != generics.len()
                    || generics.iter().zip(params).any(|(g, (name, _))| {
                        g.name != *name
                            || g.kind != GenericKind::Type
                            || g.logical
                            || g.default.is_some()
                    })
                {
                    self.diags.push(error(
                        "expected the subject's type parameters in declaration order".into(),
                    ));
                    return;
                }
                inherited = adt.bounds.clone();
                let Some(splice) = reader
                    .node(origin, implementation)
                    .child(K::Generics)
                    .and_then(|g| g.child(K::Splice))
                else {
                    self.diags.push(error(
                        "missing the selected implementation parameter list".into(),
                    ));
                    return;
                };
                for (i, (g, (_, traits))) in generics.iter_mut().zip(params).enumerate() {
                    // Node numbers in the subject file are not valid in the producer.
                    g.decl = splice.index();
                    g.bound_nodes.clear();
                    let receiver = self.interner.mk(Kind::Param(i as u32));
                    for &interface in traits {
                        let goal = TraitApplication {
                            interface,
                            receiver,
                            arguments: vec![],
                        };
                        if !inherited.contains(&goal) {
                            inherited.push(goal);
                        }
                    }
                }
            }
            let params: Vec<_> = (0..generics.len())
                .map(|i| self.interner.mk(Kind::Param(i as u32)))
                .collect();
            let args = self.interner.mk_list(&params);
            let ty = self.interner.mk(Kind::Adt(subject, args));
            let mut methods = Vec::new();
            for selected in items {
                let name = &selected.name;
                let clashes = !is_trait
                    && self.impls_of.get(&subject).into_iter().flatten().any(|i| {
                        let imp = &self.impls[i.0 as usize];
                        imp.interface.is_none()
                            && (imp
                                .methods
                                .iter()
                                .any(|fid| self.fns.name(fid.0 as usize) == name.as_ref())
                                || imp.consts.iter().any(|c| c.name == name.as_ref()))
                    });
                if clashes || (!is_trait && !names.insert((subject, name.clone()))) {
                    self.diags.push((
                        req.file,
                        Diagnostic::new(
                            codes::METHOD_CLASH,
                            format!("the derive would declare `{name}` twice"),
                            bound.span(),
                            if clashes {
                                "this name already belongs to the subject".to_owned()
                            } else {
                                format!("{name} is generated twice")
                            },
                        ),
                    ));
                    return;
                }
                let Some(concrete) = sites
                    .get(&selected.site)
                    .and_then(|site| concrete(&reader, self, &req, ty, site, selected, written))
                else {
                    self.diags.push(error(
                        "expected a checked function and visible runtime fields of this subject"
                            .into(),
                    ));
                    return;
                };
                methods.push(concrete);
            }
            batches.push((
                req,
                ty,
                (origin, implementation),
                methods,
                bound.span(),
                result,
                generics,
                inherited,
            ));
        }
        let aliases = std::mem::take(&mut self.aliases);
        let mut pending = Vec::new();
        for (req, ty, (origin, implementation), methods, span, result, generics, inherited) in
            batches
        {
            let owner = ImplId(self.impls.unrecorded().len() as u32);
            let entry = self.fn_of_item[&req.entry];
            if !self.fns[entry.0 as usize].bounds.is_empty() {
                subjects.push((entry, req.subject, req.file, span, Some(owner)));
            }
            if matches!(result.body, EvaluatedBody::Expression(_)) {
                self.record_method_entry(owner, self.fn_of_item[&req.entry]);
            }
            if !result.requirements.is_empty() {
                requirements.push((owner, req.subject, req.entry, req.file, span, result));
            }
            implementation_with(
                &reader,
                self,
                &aliases,
                origin,
                reader.node(origin, implementation),
                generics,
                Some(ty),
            );
            if !inherited.is_empty() {
                let imp = &mut self.impls[owner.0 as usize];
                imp.bounds.extend(inherited.iter().cloned());
                for &fid in &imp.methods {
                    self.fns[fid.0 as usize]
                        .bounds
                        .splice(..0, inherited.iter().cloned());
                }
            }
            let mut fields = FastMap::default();
            for Concrete { binding, signature } in methods {
                fields.insert(binding.selected.name.to_string(), binding);
                if let Some(mut signature) = signature {
                    // After substitution the only free parameters are those
                    // of the receiver, in the implementation's order.
                    let imp = &self.impls[owner.0 as usize];
                    signature.generics.clone_from(&imp.generics);
                    signature.logical_tys.clone_from(&imp.logical_tys);
                    signature.inherited_generics = signature.generics.len();
                    signature.bounds.splice(..0, inherited.iter().cloned());
                    signature.owner = Some(owner);
                    let fid = self.fns.push(signature);
                    self.impls[owner.0 as usize].methods.push(fid);
                }
            }
            let projects = if let Some(Output::Trait { interface, .. }) = req.output {
                if !fields.is_empty() {
                    self.bind_selectors(owner, fields);
                }
                self.register_derived_bound(req.file, req.bound, interface, owner);
                for &fid in &self.impls[owner.0 as usize].methods {
                    self.fns[fid.0 as usize].visibility_file = req.file;
                }
                false
            } else {
                self.bind_selectors(owner, fields);
                true
            };
            if self
                .tag_generated(
                    resolved,
                    req.subject,
                    req.entry,
                    owner,
                    projects,
                    (req.file, req.bound),
                )
                .is_none()
            {
                self.diags.push((
                    req.file,
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        "could not identify this implementation uniquely",
                        reader.node(req.file, req.bound).span(),
                        "a subject may use the same declaring macro only once",
                    ),
                ));
            }
            pending.push(owner);
        }
        self.aliases = aliases;
        self.declaring_methods.end = self.fns.len() as u32;
        if !self.diags.iter().any(|(_, d)| !d.is_warning()) {
            if complete {
                self.members_ready();
            }
            // Checking the quotes may have populated the solver with the
            // pre-expansion implementation sets and their transitive closure.
            // Invalidate once for the batch, before solving any field bounds.
            if !pending.is_empty() {
                self.solver = Default::default();
            }
            let stage = self.generated.as_ref().map_or(0, |g| g.stages.len());
            for id in pending {
                Arc::make_mut(self.generated.as_mut().unwrap())
                    .stages
                    .insert(id, stage);
                self.index_impl(id.0 as usize);
            }
            if !complete {
                return;
            }
            let Obligations {
                subjects,
                requirements,
            } = std::mem::take(obligations);
            // Other implementations from this batch may supply evidence.
            // Never memoize an answer by field count or name alone.
            for (entry, subject, file, span, owner) in subjects {
                let ty = if let Some(id) = owner {
                    self.impls[id.0 as usize].self_ty
                } else {
                    let args = self.interner.mk_list(&[]);
                    self.interner.mk(Kind::Adt(subject, args))
                };
                for obligation in &self.fns[entry.0 as usize].bounds {
                    let goal = TraitApplication {
                        receiver: ty,
                        ..obligation.clone()
                    };
                    let name = &reader.item(goal.interface).name;
                    let evidence = if !goal.arguments.is_empty() {
                        Err("a subject requirement with trait arguments is unsupported")
                    } else if let Some(id) =
                        owner.filter(|_| !self.adts[&subject].generics.is_empty())
                    {
                        let mut store = crate::ty::Types::new(&self.interner);
                        Ok(crate::founded::projection_evidence(
                            self,
                            &mut store,
                            owner,
                            &self.impls[id.0 as usize].bounds,
                            goal.interface,
                            &[ty],
                        )
                        .is_some())
                    } else {
                        crate::queries::ground_requirement(&reader, self, &self.interner, &goal)
                            .map_err(|_| "cannot resolve the subject requirement")
                    };
                    let problem = match evidence {
                        Ok(true) => {
                            // Only this implementation may use the subject
                            // dictionary supplied by the completed batch.
                            if let Some(id) = owner {
                                Arc::make_mut(self.generated.get_or_insert_with(Default::default))
                                    .required
                                    .insert((id, ty, goal.interface));
                            }
                            continue;
                        }
                        Ok(false) => "the macro requires this trait on the subject",
                        Err(reason) => reason,
                    };
                    if let Some(id) = owner {
                        Arc::make_mut(self.generated.get_or_insert_with(Default::default))
                            .rejected
                            .insert(id);
                    }
                    self.diags.push((
                        file,
                        Diagnostic::new(
                            codes::MACRO_STAGE,
                            format!("subject `{}` requires `{name}`", reader.item(subject).name),
                            span,
                            problem,
                        ),
                    ));
                }
            }
            for (owner, subject, entry, file, span, output) in requirements {
                for request in &output.requirements {
                    let Some(field) = required_member(&self.adts[&subject], request, |name| {
                        reader.listed_in_spec(subject, name) != Some(false)
                    }) else {
                        self.diags.push((
                            file,
                            Diagnostic::new(
                                codes::MACRO_STAGE,
                                "invalid field requirement",
                                span,
                                "expected a visible field of this subject",
                            ),
                        ));
                        continue;
                    };
                    match check_field(Some(owner), &reader, self, field.ty, &request.site) {
                        FieldCheck::Missing(name) => {
                            let macro_name = &reader.item(entry).name;
                            let source = self.adts[&subject].file;
                            let path =
                                crate::typed_out::fn_path(resolved, self, self.fn_of_item[&entry]);
                            if let Some(output) = self.composed_output(subject, &path) {
                                let ty = crate::show_in(
                                    &reader,
                                    &self.interner,
                                    &self.adts[&subject].generics,
                                    field.ty,
                                );
                                let mut d = Diagnostic::new(
                                    codes::MACRO_STAGE,
                                    format!("{ty} does not implement {name}"),
                                    span,
                                    format!(
                                        "field `{}` of `{}` requires `{name}`",
                                        field.name, output.name
                                    ),
                                );
                                if let Some(text) = &request.message {
                                    d = d.note(text.clone());
                                }
                                self.diags.push((file, d));
                                continue;
                            }
                            if let Some((at, origin)) = resolved.world.chosen_derive(file, span) {
                                let ty = crate::show_in(
                                    &reader,
                                    &self.interner,
                                    &self.adts[&subject].generics,
                                    field.ty,
                                );
                                let mut d = Diagnostic::new(
                                    codes::MACRO_STAGE,
                                    format!("{ty} does not implement {name}"),
                                    at,
                                    format!("field `{}` of {origin} requires `{name}`", field.name),
                                );
                                if let Some(text) = &request.message {
                                    d = d.note(text.clone());
                                }
                                self.diags.push((file, d));
                                continue;
                            }
                            let d = Diagnostic::new(
                                codes::MACRO_STAGE,
                                match self.interner.global_kind(field.ty) {
                                    Kind::Param(slot) => format!(
                                        "{} does not implement {name}",
                                        self.adts[&subject].generics[slot as usize].name
                                    ),
                                    _ => format!("field `{}` requires `{name}`", field.name),
                                },
                                field.span,
                                format!("required by macro `{macro_name}`"),
                            );
                            let d = match &request.message {
                                Some(text) => d.note(text.clone()),
                                None => d,
                            };
                            let d = if source == file {
                                d.also(span, "requested here")
                            } else {
                                d.related(
                                    &resolved.world.file(file).source(),
                                    span,
                                    "requested here",
                                )
                            };
                            self.diags.push((source, d));
                            continue;
                        }
                        FieldCheck::Unsupported(name) => {
                            // Prefer the same source and reason the ordinary export would report.
                            let item = reader.item(subject);
                            let decl = reader.node(item.file, item.node);
                            let (file, at, what) = match crate::typed_out::require_expanded_derives(
                                resolved, self, subject, decl,
                            ) {
                                Err(e)
                                    if e.problem
                                        == Some(crate::typed_out::SourceProblem::MissingDerive) =>
                                {
                                    self.diags.push((
                                        item.file,
                                        Diagnostic::new(
                                            codes::MACRO_STAGE,
                                            e.what,
                                            reader.node(item.file, e.node).span(),
                                            "this trait has no registered derive macro",
                                        ),
                                    ));
                                    break;
                                }
                                Err(e) => {
                                    (item.file, reader.node(item.file, e.node).span(), e.what)
                                }
                                Ok(()) => (
                                    file,
                                    span,
                                    format!(
                                        "checking whether field `{}` implements `{name}`",
                                        field.name
                                    ),
                                ),
                            };
                            self.diags.push((
                                file,
                                Diagnostic::new(
                                    proverb_syntax::Code(300),
                                    format!("the compiler does not support {what} yet"),
                                    at,
                                    "cannot check this derive's field requirements",
                                ),
                            ));
                            break;
                        }
                        FieldCheck::Met => {}
                    }
                    if matches!(self.interner.kind(field.ty), Kind::Adt(..)) {
                        let generated = Arc::make_mut(self.generated.as_mut().unwrap());
                        generated.required.extend(
                            request
                                .site
                                .traits
                                .iter()
                                .map(|&interface| (owner, field.ty, interface)),
                        );
                    }
                }
            }
        }
    }
}
