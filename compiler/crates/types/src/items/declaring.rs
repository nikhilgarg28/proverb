//! Fixed declaring templates (RFC 0016, `macro.fn.tier`).
//!
//! One generic implementation is checked in the defining file. The
//! declaring stage makes its methods available on exactly the requested
//! receiver heads. A method that observes its subject instead gets a
//! concrete owner and a separate body key per receiver. Both paths use
//! the original resolved syntax and ordinary method lookup.

use super::*;

/// Only the unique type parameter of an Impl producer can carry
/// this requirement. Template validation ties it to the input view.
pub(super) fn model_subject(reader: &Reader<'_>, file: FileId, bound: Node<'_>) -> bool {
    let Some(parameter) = bound
        .parent()
        .and_then(|bs| bs.parent())
        .filter(|p| p.kind() == K::GenericParam)
    else {
        return false;
    };
    let Some(generics) = parameter
        .parent()
        .filter(|&g| g.kind() == K::Generics && single(g).is_some())
    else {
        return false;
    };
    generics.parent().is_some_and(|decl| {
        decl.kind() == K::MacroItem
            && decl
                .child(K::Ret)
                .and_then(single)
                .and_then(|ret| output(reader, file, ret))
                .is_some_and(|ty| marker(reader, file, ty, "macros.impl"))
    })
}

/// A selected method no longer has the producer's generic binder.
/// Recover only the bounds of the exact binder naming its subject.
pub(crate) fn subject_bounds<'s>(
    reader: &Reader<'_>,
    sigs: &'s Sigs,
    file: FileId,
    at: Node<'_>,
    decl: u32,
) -> Option<&'s [TraitApplication]> {
    if !subject_alias(reader, file, at, decl) {
        return None;
    }
    let quote =
        std::iter::successors(at.parent(), |n| n.parent()).find(|n| n.kind() == K::TemplateExpr)?;
    let producer = sigs.impl_quote(file, quote.index())?.producer;
    let f = &sigs.fns[producer.0 as usize];
    let [subject] = f.generics.as_slice() else {
        return None;
    };
    (subject.decl == decl && f.file == file).then_some(&f.bounds)
}

/// A detached quotation can carry proof obligations into its producer's
/// result. Only the producer's projected prerequisites are available.
/// A splice argument executes in the producer, outside that quotation.
pub(crate) fn fragment_interface(
    reader: &Reader<'_>,
    file: FileId,
    at: Node<'_>,
    decl: Node<'_>,
) -> Option<ItemId> {
    let mut inside = false;
    for ancestor in std::iter::successors(at.parent(), |n| n.parent()) {
        if ancestor.index() == decl.index() {
            if !inside || !producer(reader, file, decl) {
                return None;
            }
            let ret = output(reader, file, decl.child(K::Ret)?.only_child()?)?;
            if !marker(reader, file, ret, "macros.impl") {
                return None;
            }
            return result_trait(reader, file, single(last_args(ret)?)?);
        }
        match ancestor.kind() {
            K::TemplateExpr => inside = true,
            K::Splice if !inside => return None,
            K::ImplItem | K::FnItem | K::MacroItem => return None,
            _ => {}
        }
    }
    None
}

/// The trait of the enclosing checked implementation, if any.
/// Its prerequisites apply inside this method only.
pub(crate) fn quoted_interface(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    mut node: Node<'_>,
) -> Option<ItemId> {
    while let Some(parent) = node.parent() {
        if parent.kind() == K::ImplItem {
            let quote = parent.parent()?;
            sigs.impl_quote(file, quote.index())?;
            parent.child(K::For)?;
            return registrations::item(
                reader,
                file,
                parent.child(K::PathType)?,
                ItemKind::Interface,
            );
        }
        node = parent;
    }
    None
}

/// A closed method is checked separately from the producer. Recover the
/// shape from the already validated input of its enclosing declaration.
pub(crate) fn record_subject(reader: &Reader<'_>, file: FileId, method: Node<'_>) -> bool {
    std::iter::successors(method.parent(), |n| n.parent())
        .find(|n| matches!(n.kind(), K::MacroItem | K::FnItem))
        .and_then(|decl| decl.child(K::Params))
        .and_then(|params| subject_parameter(reader, file, params))
        .and_then(|param| param.child(K::PathType))
        .is_some_and(|ty| marker(reader, file, ty, "macros.struct"))
}

impl Generic {
    pub(crate) fn requires_derived_model(&self, reader: &Reader<'_>, file: FileId) -> bool {
        self.bound_nodes
            .iter()
            .any(|&at| derived_model(reader, file, at))
    }
}

fn derived_model(reader: &Reader<'_>, file: FileId, at: u32) -> bool {
    reader
        .node(file, at)
        .child(K::PathType)
        .and_then(last_segment)
        .and_then(|last| std_name(reader.def(file, last.index())))
        .is_some_and(|(name, ..)| name == "DerivedModel")
}

fn marker(reader: &Reader<'_>, file: FileId, node: Node<'_>, key: &str) -> bool {
    node.kind() == K::PathType
        && node.child(K::ValueArgs).is_none()
        && matches!(last_segment(node).and_then(|name| reader.def(file, name.index())),
            Some(Def::Item(id)) if reader.std().lang_item(key) == Some(id))
}

/// Keep the wrapper in the checked signature. Only the header pass
/// looks through the standard Result with the macro error type.
pub(super) fn output<'r>(reader: &Reader<'_>, file: FileId, ret: Node<'r>) -> Option<Node<'r>> {
    if !marker(reader, file, ret, "result") {
        return Some(ret);
    }
    let mut args = last_args(ret)?.children().filter(|n| !n.is_token());
    let code = args.next()?;
    let error = args.next()?;
    (args.next().is_none()
        && marker(reader, file, error, "macros.error")
        && last_args(error).is_none())
    .then_some(code)
}

fn module_header(reader: &Reader<'_>, file: FileId, ret: Node<'_>) -> bool {
    let Some(code) = output(reader, file, ret) else {
        return false;
    };
    if code.index() != ret.index() && last_args(code).is_some() {
        return false;
    }
    ["macros.struct", "macros.enum", "macros.items", "macros.fn"]
        .iter()
        .any(|key| marker(reader, file, code, key))
}

/// The written-only record input table is cleared after placement.
/// Recognize the same resolved parameter in the final declaration pass.
pub(super) fn accepts_derives(reader: &Reader<'_>, file: FileId, decl: Node<'_>) -> bool {
    let Some(params) = decl.child(K::Params) else {
        return false;
    };
    let mut params = params.children().filter(|n| !n.is_token());
    let Some(subject) = params.next().and_then(|n| n.child(K::PathType)) else {
        return false;
    };
    let Some(array) = params.next().and_then(|n| n.child(K::PathType)) else {
        return false;
    };
    params.next().is_none()
        && marker(reader, file, subject, "macros.struct")
        && marker(reader, file, array, "macros.const_array")
        && last_args(array)
            .and_then(single)
            .is_some_and(|ty| marker(reader, file, ty, "macros.trait"))
        && decl
            .child(K::Ret)
            .and_then(single)
            .is_some_and(|ret| module_header(reader, file, ret))
}

pub(super) fn entry(reader: &Reader<'_>, file: FileId, decl: Node<'_>) -> bool {
    decl.child(K::Ret)
        .and_then(|ret| ret.only_child())
        .is_some_and(|ret| {
            output(reader, file, ret).is_some_and(|code| marker(reader, file, code, "macros.impl"))
                || module_header(reader, file, ret)
        })
}

fn single(n: Node<'_>) -> Option<Node<'_>> {
    let mut children = n.children().filter(|c| !c.is_token());
    let only = children.next()?;
    children.next().is_none().then_some(only)
}

fn tail(block: Node<'_>) -> Option<Node<'_>> {
    let stmt = single(block)?;
    if stmt.kind() != K::ExprStmt || stmt.child(K::Semi).is_some() {
        return None;
    }
    single(stmt)
}

#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
enum Subject {
    Struct,
    Enum,
    Either,
}

/// Only resolved coordinates cross the prefix boundary. The syntax and
/// bindings still come from the producer, never the importing package.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct Registered {
    entry: ItemId,
    shape: Subject,
    source: FileId,
    implementation: u32,
    output: Option<members::Output>,
}

impl Subject {
    fn accepts(self, kind: AdtKind) -> bool {
        match self {
            Self::Struct => kind == AdtKind::Struct,
            Self::Enum => kind == AdtKind::Enum,
            Self::Either => matches!(kind, AdtKind::Struct | AdtKind::Enum),
        }
    }
}

mod constructors;

// The declaration view is positional. Subsequent inputs are either
// one options record or named scalars, never a mixture of the two.
fn subject_parameter<'r>(reader: &Reader<'_>, file: FileId, params: Node<'r>) -> Option<Node<'r>> {
    let mut parts = params.children().filter(|n| !n.is_token()).peekable();
    let first = parts.next()?;
    let mut scalars = false;
    while let Some(param) = parts.next() {
        let ty = param.child(K::PathType)?;
        if param.kind() != K::Param
            || param.child(K::DotDot).is_some()
            || param.child(K::Mut).is_some()
        {
            return None;
        }
        if macro_scalar(reader, file, ty).is_some() {
            scalars = true;
        } else if scalars
            || parts.peek().is_some()
            || !matches!(reader.def(file, last_segment(ty)?.index()),
                Some(Def::Item(id)) if reader.item(id).kind == ItemKind::Struct)
        {
            return None;
        }
    }
    Some(first)
}

/// The subject can introduce an abstract index, but the types of
/// constant arguments must already be closed at the declaration.
fn open_constant<'r>(reader: &Reader<'_>, file: FileId, decl: Node<'r>) -> Option<Node<'r>> {
    if decl.kind() != K::MacroItem {
        return None;
    }
    let mut params = decl
        .child(K::Params)?
        .children()
        .filter(|p| p.kind() == K::Param);
    let subject = params.next()?.child(K::PathType)?;
    if !["macros.struct", "macros.enum", "macros.decl"]
        .iter()
        .any(|tag| marker(reader, file, subject, tag))
    {
        return None;
    }
    params.filter_map(|p|p.children().find(|n|n.kind().is_type_node()))
        .filter(|&ty| !marker(reader,file,ty,"macros.expr")
            && !(marker(reader,file,ty,"macros.const_array") && last_args(ty).and_then(single).is_some_and(|element|marker(reader,file,element,"macros.expr"))))
        .flat_map(|ty|ty.subtree())
        .find(|n|n.kind()==K::Ident && matches!(reader.def(file,n.index()),Some(Def::Local(local)) if local.kind==LocalKind::Generic))
}

fn indexed_helper(decl: Node<'_>) -> bool {
    decl.kind() == K::FnItem
        && decl
            .child(K::Ret)
            .and_then(single)
            .and_then(last_args)
            .is_some_and(|args| args.child(K::WherePred).is_some())
}

pub(super) fn result_trait(reader: &Reader<'_>, file: FileId, pred: Node<'_>) -> Option<ItemId> {
    let bound = single(pred.child(K::Bounds)?)?;
    if bound.child(K::Question).is_some() {
        return None;
    }
    registrations::item(reader, file, single(bound)?, ItemKind::Interface)
}

/// `Impl` producers with a reserved output header have an ordinary
/// body job. The item pass still owns the header and its collisions.
pub(super) fn producer(reader: &Reader<'_>, file: FileId, decl: Node<'_>) -> bool {
    if indexed_helper(decl) && entry(reader, file, decl) {
        return true;
    }
    if decl.kind() == K::MacroItem && reader.std().record_input(file, decl.index()) {
        return true;
    }
    decl.kind() == K::MacroItem
        && decl
            .child(K::Params)
            .and_then(|ps| subject_parameter(reader, file, ps))
            .and_then(|p| p.child(K::PathType))
            .is_some_and(|t| {
                ["macros.struct", "macros.enum", "macros.decl"]
                    .iter()
                    .any(|key| marker(reader, file, t, key))
            })
        && decl
            .child(K::Ret)
            .and_then(single)
            .and_then(|ret| output(reader, file, ret))
            .is_some_and(|ret| {
                let Some(block) = decl.child(K::Block) else {
                    return false;
                };
                if !marker(reader, file, ret, "macros.impl") {
                    return false;
                }
                match last_args(ret).and_then(single).map(|t| t.kind()) {
                    Some(K::WherePred) => {
                        !tail(block).is_some_and(|t| t.kind() == K::TemplateExpr)
                            || constructors::quotations(block).any(|q| {
                                q.child(K::ImplItem)
                                    .and_then(|i| i.child(K::ItemList))
                                    .and_then(single)
                                    .is_some_and(computed_method)
                            })
                    }
                    Some(K::PathType) => {
                        // An unconditional closed impl has no producer to
                        // execute. Keep a single checked generic body even
                        // in a checker with no evaluation service.
                        if let Some(quote) = tail(block)
                            && quote.kind() == K::TemplateExpr
                            && let Some(list) =
                                quote.child(K::ImplItem).and_then(|i| i.child(K::ItemList))
                            && list.child(K::FnItem).is_some()
                            && !quote.subtree().any(|n| n.kind() == K::Splice)
                            && decl.child(K::Params).and_then(single).is_some()
                            && decl
                                .child(K::Generics)
                                .and_then(single)
                                .is_some_and(|g| g.child(K::Bounds).is_none())
                            && decl
                                .child(K::Ret)
                                .and_then(single)
                                .is_some_and(|t| t.index() == ret.index())
                            && list.children().filter(|c| !c.is_token()).all(|m| {
                                m.kind() == K::FnItem
                                    && reader.unrecorded().world.visibility_of(file, m)
                                        == Vis::Public
                            })
                        {
                            return false;
                        }
                        let mut quotes = constructors::quotations(block).peekable();
                        quotes.peek().is_none()
                            || quotes.any(|q| constructors::has_header(q).is_some())
                    }
                    _ => false,
                }
            })
}
pub(crate) use constructors::subject_initializer;
pub(super) use constructors::{parameter_token, subject_alias};
mod registrations;

fn computed_method(member: Node<'_>) -> bool {
    member
        .child(K::Params)
        .is_some_and(|p| p.children().any(|c| c.child(K::Splice).is_some()))
        || member.child(K::Block).is_some_and(|body| {
            body.subtree().any(|n| {
                n.kind() == K::Splice && !n.parent().is_some_and(|p| p.kind() == K::FieldExpr)
            })
        })
}

fn method(reader: &Reader<'_>, file: FileId, member: Node<'_>, inherited: bool) -> Option<()> {
    if member.kind() != K::FnItem
        || if inherited {
            member.child(K::Vis).is_some()
        } else {
            reader.unrecorded().world.visibility_of(file, member) != Vis::Public
        }
        || member.children().any(|c| {
            !c.is_token()
                && !matches!(c.kind(), K::Vis | K::Params | K::Ret | K::Block)
                && !(inherited && c.kind() == K::Gives)
        })
        || (!inherited && member.child(K::Logic).is_some())
        || member.child(K::Extern).is_some()
    {
        return None;
    }
    let params = member.child(K::Params)?;
    // Check computed bodies under their reserved parameter binders.
    if computed_method(member) {
        return (inherited
            && constructors::parameter_operands(member).is_some()
            && contract_entries(member, K::Gives).all(|entry| entry.proof_annotation().is_some())
            && single(member.parent()?).is_some())
        .then_some(());
    }
    if let Some(receiver) = params.child(K::SelfParam)
        && (receiver.child(K::Amp).is_none()
            || receiver.child(K::Mut).is_some()
            || receiver.child(K::Colon).is_some())
    {
        return None;
    }
    if inherited {
        // Registered methods are checked under abstract Self, then again
        // in the subject's impl. The declaring closure checks dependencies.
        // Signatures remain fixed. Only field selections inside the body
        // can be supplied by a computed implementation.
        let body = member.child(K::Block)?;
        return (!member.subtree().any(|n| {
            matches!(n.kind(), K::TemplateExpr | K::BangExpr | K::MacroInvocation)
                || (n.kind() == K::Splice
                    && (n.index() < body.index()
                        || !n.parent().is_some_and(|p| p.kind() == K::FieldExpr)))
        }))
        .then_some(());
    }
    // Closed bodies use ordinary checking and the declaring-closure
    // dependency check. Never capture a parameter of the producer.
    let body = member.child(K::Block)?;
    for node in body.subtree() {
        match node.kind() {
            K::TemplateExpr | K::BangExpr | K::MacroInvocation | K::Splice => return None,
            K::MethodCall
                if node
                    .child(K::PathExpr)
                    .is_some_and(|p| p.subtree().any(|t| t.kind() == K::SelfLower)) =>
            {
                return None;
            }
            K::PathExpr
                if matches!(last_segment(node).and_then(|n| reader.def(file, n.index())),
                Some(Def::Local(l)) if l.kind == LocalKind::Param && l.decl < member.index()) =>
            {
                return None;
            }
            _ => {}
        }
    }
    Some(())
}

#[derive(Clone, Copy)]
struct Construction {
    consumes: bool,
}

enum Template {
    Shared(Vec<Generic>),
    Trait(ItemId, Vec<Generic>),
    Construction(FileId, Construction),
    Members(FileId, members::MemberSites),
}

fn template<'r>(
    reader: &Reader<'r>,
    file: FileId,
    decl: Node<'r>,
    header: impl FnOnce() -> Option<(Node<'r>, Template)>,
) -> Option<(Node<'r>, Template, Subject)> {
    let generics = read_generics(reader, file, decl, &[]);
    let [s] = generics.as_slice() else {
        return None;
    };
    if s.kind != GenericKind::Type
        || (s
            .bound_nodes
            .iter()
            .filter(|&&at| !derived_model(reader, file, at))
            .count()
            != usize::from(s.maybe_linear)
            && !producer(reader, file, decl))
        || s.default.is_some()
        || decl.children().any(|n| {
            !n.is_token()
                && !(n.kind() == K::Attr && numbered_producer(reader, file, decl))
                && !matches!(
                    n.kind(),
                    K::Vis | K::MacroWord | K::Generics | K::Params | K::Ret | K::Block
                )
        })
    {
        return None;
    }
    let params = decl.child(K::Params)?;
    let param = if producer(reader, file, decl) {
        subject_parameter(reader, file, params)?
    } else {
        single(params)?
    };
    let subject = param.child(K::PathType)?;
    let ret = output(reader, file, decl.child(K::Ret)?.only_child()?)?;
    let variable = |t: Node<'_>| {
        t.kind() == K::PathType
            && last_args(t).is_none()
            && t.child(K::ValueArgs).is_none()
            && matches!(last_segment(t).and_then(|x| reader.def(file, x.index())),
                      Some(Def::Local(local)) if local.kind == LocalKind::Generic && local.decl == s.decl)
    };
    let shape = if marker(reader, file, subject, "macros.struct") {
        Subject::Struct
    } else if marker(reader, file, subject, "macros.enum") {
        Subject::Enum
    } else if marker(reader, file, subject, "macros.decl") {
        Subject::Either
    } else {
        return None;
    };
    if param.kind() != K::Param
        || param.child(K::Mut).is_some()
        || !variable(single(last_args(subject)?)?)
    {
        return None;
    }
    let result = single(last_args(ret)?)?;
    let interface = if result.kind() == K::WherePred {
        if !variable(result.child(K::PathType)?) {
            return None;
        }
        Some(result_trait(reader, file, result)?)
    } else {
        if !variable(result) {
            return None;
        }
        None
    };
    let block = decl.child(K::Block)?;
    if let Some(id) = interface {
        let mut first = None;
        for quote in constructors::quotations(block) {
            let imp = single(quote)?;
            if imp.kind() != K::ImplItem
                || imp.child(K::Generics).is_some_and(|g| {
                    !single(g).is_some_and(|n| n.kind() == K::Splice)
                        || !imp
                            .child(K::ItemList)
                            .and_then(single)
                            .is_some_and(computed_method)
                })
                || imp.child(K::For).is_none()
                || imp.child(K::WhereClause).is_some()
            {
                return None;
            }
            let mut paths = imp.children().filter(|n| n.kind().is_type_node());
            if registrations::item(reader, file, paths.next()?, ItemKind::Interface)? != id
                || !variable(paths.next()?)
            {
                return None;
            }
            for m in imp.child(K::ItemList)?.children().filter(|n| !n.is_token()) {
                method(reader, file, m, true)?;
            }
            first.get_or_insert(imp);
        }
        // An executable declaration can obtain every implementation
        // from helpers. Only a closed declaration needs a local body.
        let first = first.or_else(|| producer(reader, file, decl).then_some(decl))?;
        if !producer(reader, file, decl)
            && (single(tail(block)?)?.index() != first.index()
                || first.subtree().any(|n| n.kind() == K::Splice))
        {
            return None;
        }
        return Some((first, Template::Trait(id, generics), shape));
    }
    if producer(reader, file, decl) {
        if !matches!(shape, Subject::Struct | Subject::Enum) {
            return None;
        }
        let (imp, plan) = header()?;
        if matches!(
            plan,
            Template::Construction(_, Construction { consumes: true })
        ) && matches!(shape, Subject::Enum)
        {
            return None;
        }
        return Some((imp, plan, shape));
    }
    let quote = tail(block)?;
    let imp = single(quote)?;
    if quote.kind() != K::TemplateExpr
        || imp.kind() != K::ImplItem
        || imp.child(K::Generics).is_some()
        || imp.child(K::For).is_some()
        || imp.child(K::WhereClause).is_some()
    {
        return None;
    }
    let list = imp.child(K::ItemList)?;
    let mut paths = imp.children().filter(|n| n.kind().is_type_node());
    if !variable(paths.next()?) {
        return None;
    }
    if s.maybe_linear {
        return None;
    }
    list.child(K::FnItem)?;
    for m in list.children().filter(|n| !n.is_token()) {
        method(reader, file, m, false)?;
    }
    Some((imp, Template::Shared(generics), shape))
}

/// Closed quotes have no executable function ID. The resolved producer
/// header supplies the subject permission for either evaluation path,
/// including registrations read from a stored library. Field witnesses
/// carry independent bounds.
fn subject_requirements(reader: &Reader<'_>, id: ItemId) -> Option<Generic> {
    let item = reader.item(id);
    let decl = reader.node(item.file, item.node);
    let mut parameters = read_generics(reader, item.file, decl, &[]);
    if parameters.len() != 1 {
        return None;
    }
    parameters.pop()
}

/// Model replacements attach to the nominal head, independently of
/// the field layout. Use the merged index, including later impls.
fn written_model(sigs: &Sigs, subject: ItemId) -> bool {
    let Some(model) = sigs.model_trait else {
        return false;
    };
    sigs.implementations(model).iter().any(|i| {
        let ty = sigs.impls[i.0 as usize].self_ty;
        matches!(sigs.interner.global_kind(ty), Kind::Adt(owner,_) if owner==subject)
    })
}

fn reject(sigs: &mut Sigs, file: FileId, at: Node<'_>, message: &str, label: &str) {
    sigs.diags.push((
        file,
        Diagnostic::new(codes::MACRO_STAGE, message, at.span(), label),
    ));
}

// Bind the operations once, after the ordinary impl index has been
// assembled. The resolver has checked the alias of each accumulator
// and the element category before recording an ordered list.
fn check_appends(reader: &Reader<'_>, sigs: &mut Sigs, file: FileId, body: Node<'_>) {
    let mut seen = [false; 2];
    for expr in body.subtree() {
        let (i, tr, method) = match expr.kind() {
            K::BinExpr if expr.child(K::Plus).is_some() => (0, "Add", "add"),
            K::AssignExpr if expr.child(K::PlusEq).is_some() => (1, "AddAssign", "add_assign"),
            _ => continue,
        };
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        if reader
            .std()
            .lang_item("macros.fragments")
            .and_then(|id| sigs.fragment_operator(reader, id, tr, method))
            .is_none()
        {
            reject(
                sigs,
                file,
                expr,
                "cannot join these fragments",
                "expected the standard sequence operator",
            );
        }
    }
}

// The field handle promises no evidence about its type. An enclosing
// constructor must therefore accept even a non-discardable type.
// Work with the resolved signature, never the spelling (even for Option).
pub(super) fn check_field_constructors(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    file: FileId,
    body: Node<'_>,
) {
    // The header pass accepts only unary applications over an opaque
    // projection here. Visit each constructor once, even inside tuple
    // results or several parameters referring to the same field.
    for part in body
        .subtree()
        .filter(|n| matches!(n.kind(), K::Field | K::Params | K::Ret))
    {
        for t in part.subtree().filter(|n| n.kind() == K::PathType) {
            if last_args(t).is_none() {
                continue;
            }
            let valid = last_segment(t)
                .and_then(|name| reader.def(file, name.index()))
                .is_some_and(|def| matches!(def, Def::Item(id) if
                    sigs.adts.get(&id).is_some_and(|adt| {
                        matches!(adt.generics.as_slice(), [p] if p.kind == GenericKind::Type && p.maybe_linear && !p.copy && !p.logical)
                        && adt.indices.is_empty() && adt.bounds.is_empty() && adt.equalities.is_empty() && !adt.foreign
                    })
                ));
            if !valid {
                reject(
                    sigs,
                    file,
                    t,
                    "the constructor cannot take an arbitrary field type",
                    "expected a single type parameter with only `?Discard`",
                );
                break;
            }
        }
    }
}

/// A projection in a field loop denotes one abstract, possibly linear
/// type for the whole function. The parameter uses the actual binder
/// index, so a local with the same spelling cannot supply its type.
pub(super) fn field_binder(reader: &Reader<'_>, file: FileId, t: Node<'_>) -> Option<u32> {
    let member = t.child(K::Splice)?.child(K::FieldExpr)?;
    if member.child(K::Ident)?.text(reader.text(file)) != "ty" {
        return None;
    }
    let name = last_segment(member.child(K::PathExpr)?)?;
    let Def::Local(local) = reader.def(file, name.index())? else {
        return None;
    };
    matches!(local.kind, LocalKind::Let | LocalKind::Param).then_some(local.decl)
}

/// Recover the type written on a local Field fragment. Follow immutable
/// aliases only towards earlier bindings. The resolver requires the
/// very same fragment on the method's receiver before placing it.
pub(crate) fn selector_type<'r>(
    reader: &Reader<'r>,
    file: FileId,
    field: Node<'r>,
) -> Option<Node<'r>> {
    quoted_local(reader, file, single(field.child(K::Splice)?)?)?
        .child(K::Field)?
        .children()
        .find(|c| c.kind().is_type_node())
}

/// Only the quoted producer of an immutable handle can promise the
/// syntax of a generated field or the fixed bounds of a record.
pub(super) fn quoted_local<'r>(
    reader: &Reader<'r>,
    file: FileId,
    mut path: Node<'r>,
) -> Option<Node<'r>> {
    while path.kind() == K::PathExpr {
        let Def::Local(local) = reader.def(file, last_segment(path)?.index())? else {
            return None;
        };
        if local.kind != LocalKind::Let || local.decl >= path.index() {
            return None;
        }
        let stmt = reader.node(file, local.decl).parent()?.parent()?;
        if stmt.kind() != K::LetStmt
            || stmt.child(K::Mut).is_some()
            || reader
                .node(file, local.decl)
                .parent()?
                .child(K::Mut)
                .is_some()
        {
            return None;
        }
        if let Some(template) = stmt.child(K::TemplateExpr) {
            return Some(template);
        }
        path = stmt.child(K::PathExpr)?;
    }
    None
}

impl Sigs {
    /// Each output already has an ordinary row in the merged table.
    /// There are no separately allocated methods. When templates call
    /// helpers, refresh_module_templates verifies that the roots stay
    /// the same and the body pass rechecks their declaring closure.
    pub(crate) fn independent_module_outputs(&self) -> bool {
        self.closed_functions
            .as_ref()
            .is_some_and(|table| !table.modules.is_empty())
    }

    /// Resolution compared both written and generated declarations.
    /// With no change to a placed signature, only the original templates
    /// require validation here. If their reachable helpers change, rebuild
    /// the declaring closure through the full check.
    pub(crate) fn refresh_module_templates(
        &mut self,
        resolved: &Resolved,
        changed: &[(FileId, u32)],
    ) -> Option<()> {
        let previous = self.closed_functions.take()?;
        let reader = Reader::new(resolved);
        for &(file, at) in changed {
            let item = self.identities.item_at(file, at)?;
            if !previous.modules.contains(&item)
                || !module_header(
                    &reader,
                    file,
                    reader.node(file, at).child(K::Ret)?.only_child()?,
                )
            {
                return None;
            }
        }
        prepare(&reader, self, &previous.modules, &mut Producers::default());
        let current = self.closed_functions.as_ref()?;
        (self.diags.is_empty()
            && previous.modules == current.modules
            && previous.helpers == current.helpers)
            .then_some(())
    }
}

/// Only calls within the declaring package can reach its generated
/// methods. Collect the same roots at definition time and on a live edit.
fn helper_roots(
    r: &Resolved,
    sigs: &Sigs,
    file: FileId,
    calls: &[(u32, FnId)],
    dispatch: &crate::declaring_calls::Dispatch,
) -> Vec<crate::declaring_calls::Target> {
    let world = &r.world;
    let package = |file| world.module(world.file(file).module).package;
    let mut roots = Vec::new();
    for &(site, member) in calls {
        let callee = dispatch.resolve(sigs, site, member);
        let source = sigs.fns[callee.function.0 as usize].file;
        if !world.beside_std(source) && package(source) == package(file) {
            roots.push(callee);
        }
    }
    crate::declaring_calls::Target::canonicalize(&mut roots);
    roots
}

/// Validate all definitions, including unused ones. Only after the
/// written headers are merged can a use see an imported template.
pub(super) fn prepare(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    macros: &[ItemId],
    producers: &mut Producers,
) {
    let mut captures = Vec::new();
    let mut definitions = FastMap::default();
    let mut dynamic = FastMap::default();
    let mut traits = FastMap::default();
    let mut functions = Vec::new();
    let mut headers = proverb_syntax::hash::FastSet::default();
    let mut aliases = std::mem::take(&mut sigs.aliases);
    let mut catalog = if sigs.macro_fns.last().is_some_and(|&i| i >= sigs.done_fns) {
        members::collect(reader, sigs, &aliases, &mut functions);
        constructors::Catalog::collect(reader, sigs, &aliases, &mut functions)
    } else {
        constructors::Catalog::default()
    };
    let helpers: Vec<_> = sigs
        .macro_fns
        .iter()
        .filter_map(|&i| {
            let f = &sigs.fns[i];
            (i >= sigs.done_fns && indexed_helper(reader.node(f.file, f.node)))
                .then(|| sigs.identities.item_at(f.file, f.node))
                .flatten()
        })
        .collect();
    for &id in macros.iter().chain(&helpers) {
        let item = reader.item(id);
        let file = item.file;
        let decl = reader.node(file, item.node);
        if !entry(reader, file, decl) {
            continue;
        }
        sigs.declaring_templates = true;
        catalog.check_tier(reader, sigs, id);
        // The resolver already checked and installed these closed
        // declarations to permit written signatures to name them.
        if decl
            .child(K::Ret)
            .and_then(|r| r.only_child())
            .is_some_and(|ret| module_header(reader, file, ret))
        {
            headers.insert(id);
            // Check the original of every function, including those
            // inside a local fragment that is never inserted.
            if let Some(body) = decl.child(K::Block) {
                check_field_constructors(reader, sigs, file, body);
                check_appends(reader, sigs, file, body);
                for member in body.subtree().filter(|c| c.kind() == K::FnItem) {
                    let binders = member
                        .subtree()
                        .filter_map(|n| match n.kind() {
                            K::MacroType => field_binder(reader, file, n),
                            K::FieldExpr => selector_type(reader, file, n)?
                                .subtree()
                                .filter(|n| n.kind() == K::MacroType)
                                .find_map(|t| field_binder(reader, file, t)),
                            _ => None,
                        })
                        .map(|decl| Generic {
                            decl,
                            name: "field type".into(),
                            ..self_generic(true)
                        });
                    // The receiver and the field are independent
                    // types. Neither carries Copy or Discard evidence.
                    let mut generics = Vec::new();
                    let receiver = member
                        .child(K::Params)
                        .and_then(|ps| ps.child(K::SelfParam))
                        .map(|_| {
                            generics.push(super::members::receiver_generic(reader, file, member));
                            sigs.interner.mk(Kind::Param(0))
                        });
                    for generic in binders {
                        if !generics.iter().any(|g| g.decl == generic.decl) {
                            generics.push(generic);
                        }
                    }
                    // Check a forwarding function universally in its result.
                    // The resolver has tied both argument and signature
                    // splices to the same declaration. Its opaque call
                    // produces this type. No other result can be assumed.
                    let forwarding = member
                        .child(K::Params)
                        .is_some_and(|ps| ps.child(K::Splice).is_some());
                    if forwarding {
                        generics.push(Generic {
                            name: "forwarded result".into(),
                            ..self_generic(true)
                        });
                    }
                    let mut signature = function_signature(
                        reader, sigs, &aliases, file, member, &generics, receiver, None, None, None,
                    );
                    if forwarding {
                        signature.ret = sigs.interner.mk(Kind::Param((generics.len() - 1) as u32));
                    }
                    functions.push(signature);
                }
            }
            continue;
        }
        if let Some(at) = open_constant(reader, file, decl) {
            reject(
                sigs,
                file,
                at,
                "this constant parameter type names a generic parameter",
                "use a concrete type for the constant parameter",
            );
            continue;
        }
        let Some((imp, template, shape)) =
            template(reader, file, decl, || catalog.header(sigs, id))
        else {
            // A call supplies no syntactic category for an argument.
            // There is no header to inspect in its unparsed tokens. The
            // computation checker reports the misplaced template itself.
            if producer(reader, file, decl)
                && decl.child(K::Block).is_some_and(|b| {
                    b.subtree().any(|n| {
                        n.kind() == K::TemplateExpr
                            && n.parent().is_some_and(|p| p.kind() == K::Args)
                    })
                })
            {
                continue;
            }
            reject(
                sigs,
                file,
                decl,
                "this declaring template needs a fixed implementation",
                "expected `Impl<S>` or `Impl<S: Trait>` and a matching implementation",
            );
            continue;
        };
        let mut source = file;
        let mut construction = None;
        let shared = match template {
            Template::Construction(origin, body) => {
                construction = Some(body);
                source = origin;
                None
            }
            Template::Shared(generics) => {
                let index = ImplId(sigs.impls.unrecorded().len() as u32);
                implementation_with(reader, sigs, &aliases, file, imp, generics, None);
                Some(index)
            }
            Template::Trait(interface, generics) => {
                traits.insert(id, interface);
                let executable = producer(reader, file, decl);
                let mut sites = Vec::new();
                for quote in constructors::quotations(decl.child(K::Block).unwrap()) {
                    let implementation = quote.child(K::ImplItem).unwrap();
                    let first = functions.len();
                    functions.extend(registrations::signatures(
                        reader,
                        sigs,
                        &aliases,
                        file,
                        implementation,
                        interface,
                        &generics,
                    ));
                    if !registrations::conforms(reader, sigs, interface, &functions[first..]) {
                        reject(
                            sigs,
                            file,
                            implementation,
                            "the template does not implement the stated trait",
                            "expected the trait's fixed method signatures",
                        );
                        continue;
                    }
                    if executable {
                        let owner = sigs.fn_of_item[&id];
                        let name: std::sync::Arc<str> = format!(
                            "{}::$impl{}",
                            crate::typed_out::fn_path(reader.unrecorded(), sigs, owner),
                            quote.index()
                        )
                        .into();
                        if let [method] = &functions[first..]
                            && computed_method(reader.node(file, method.node))
                        {
                            let member = reader.node(file, method.node);
                            let Some(plan) = constructors::plan(
                                reader,
                                file,
                                quote,
                                member,
                                generics[0].decl,
                                method,
                            ) else {
                                reject(
                                    sigs,
                                    file,
                                    member,
                                    "invalid method operands",
                                    "expected one variable per parameter",
                                );
                                continue;
                            };
                            sigs.record_method_body(file, plan.literal, plan.body.clone(), owner);
                            sigs.record_impl_site(owner, name.clone(), plan.literal);
                            sigs.record_impl_quote(file, quote, owner, plan.body, name.clone());
                            sites.push((name, file, implementation.index()));
                            continue;
                        }
                        let mut holes = 0;
                        if implementation.subtree().any(|n| n.kind() == K::Splice) {
                            match members::captures(reader, &mut functions[first..], &name) {
                                Ok(methods) => {
                                    captures.push((owner.0 as usize, first..functions.len()));
                                    holes = methods.iter().map(|m| m.fields.len()).sum();
                                    sigs.record_members(file, quote.index(), methods);
                                }
                                Err(at) => {
                                    reject(
                                        sigs,
                                        file,
                                        at,
                                        "expected a captured field",
                                        "use a field binding from the producer",
                                    );
                                    continue;
                                }
                            }
                        }
                        sigs.record_impl_quote(
                            file,
                            quote,
                            owner,
                            generated::MethodBody::Methods(holes),
                            name.clone(),
                        );
                        sites.push((name, file, implementation.index()));
                    }
                }
                if executable {
                    dynamic.insert(
                        id,
                        members::Output::Trait {
                            interface,
                            sites: sites.into(),
                        },
                    );
                }
                None
            }
            Template::Members(origin, sites) => {
                source = origin;
                dynamic.insert(id, members::Output::Members { sites });
                None
            }
        };
        definitions.insert(id, (shared, shape, imp, construction, source));
    }
    // The checked signature constrains the selected trait. Carry only
    // constructors of that trait reachable through evaluation edges.
    // Each retains the helper's source identity, even across files.
    for &entry in macros {
        let Some(members::Output::Trait { interface, sites }) = dynamic.get(&entry) else {
            continue;
        };
        let mut all = sites.to_vec();
        let interface = *interface;
        let producer = sigs.fn_of_item[&entry];
        for other in catalog.reachable(entry).into_iter().skip(1) {
            let Some(members::Output::Trait {
                interface: actual,
                sites,
            }) = dynamic.get(&other)
            else {
                continue;
            };
            if *actual != interface {
                continue;
            }
            let owner = sigs.fn_of_item[&other];
            for (name, file, implementation) in sites.iter() {
                if let Some(body) = sigs.impl_site(owner, name) {
                    sigs.record_impl_site(producer, name.clone(), body);
                }
                all.push((name.clone(), *file, *implementation));
            }
        }
        dynamic.insert(
            entry,
            members::Output::Trait {
                interface,
                sites: all.into(),
            },
        );
    }
    let registrations = if macros.is_empty() {
        FastMap::default()
    } else {
        registrations::collect(reader, sigs, &traits)
    };
    if !functions.is_empty() && sigs.diags.iter().all(|(_, d)| d.is_warning()) {
        // Reserve all quotes first. A producer can contain several
        // alternatives, but it has only one lexical typing environment.
        sigs.aliases = aliases;
        for (index, range) in captures {
            let job = producers.entry(index).or_insert_with(|| {
                let foreign =
                    crate::foreign::Values::new(crate::Reader::new(reader.unrecorded()), sigs);
                let mut cx =
                    crate::body_context(Reader::new(reader.unrecorded()), sigs, &foreign, true);
                cx.capture_only = true;
                crate::check::check_body(&cx, &sigs.fns[index])
            });
            if let Some(body) = &job.body {
                members::bind_captures(reader, sigs, &mut functions[range], body);
            }
            // A reader with options must be checked again with all the
            // generated evidence before it can enter the private program.
            let f = &sigs.fns[index];
            if sigs
                .macro_code
                .get(&(f.file.0, f.node))
                .is_some_and(|code| {
                    code.options(reader.unrecorded(), sigs, f, reader.node(f.file, f.node))
                        .is_some()
                })
            {
                producers.remove(&index);
            }
        }
        if sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
            return;
        }
        aliases = std::mem::take(&mut sigs.aliases);
        // Check the body in the defining environment. A receiver or
        // field type here is an abstract parameter. Only closed bodies
        // can share the exact inference result across placements.
        let foreign = crate::foreign::Values::new(crate::Reader::new(reader.unrecorded()), sigs);
        let mut cx = crate::body_context(Reader::new(reader.unrecorded()), sigs, &foreign, true);
        cx.module_template = true;
        let mut checked = closed_functions::Functions::default();
        let mut errors = Vec::new();
        let mut waiting = Vec::new();
        for f in &functions {
            let mut result = crate::check::check_body(&cx, f);
            let valid = result.diags.iter().all(|(_, d)| d.is_warning());
            // A quoted method inside a computed derive may be waiting
            // for an implementation. Keep the diagnostic until the owning
            // producer has had its prerequisites checked.
            if !valid
                && let Some(&i) = sigs.macro_fns.iter().find(|&&i| {
                    let owner = &sigs.fns[i];
                    owner.file == f.file
                        && owner.node < f.node
                        && f.node < reader.node(owner.file, owner.node).end_index()
                })
            {
                waiting.push((i, f.clone(), result.diags));
                continue;
            }
            errors.append(&mut result.diags);
            if valid {
                let roots = helper_roots(
                    reader.unrecorded(),
                    sigs,
                    f.file,
                    &result.callees,
                    &result.dispatch,
                );
                if !roots.is_empty() {
                    checked.helpers.extend_from_slice(&roots);
                    checked
                        .roots
                        .insert((f.file, f.node), roots.into_boxed_slice());
                }
                if f.generics.is_empty() {
                    checked.record(reader, f, result);
                }
            }
        }
        if macros.len() == headers.len() {
            checked.modules.extend_from_slice(macros);
        }
        crate::declaring_calls::Target::canonicalize(&mut checked.helpers);
        sigs.closed_functions = checked.shared();
        for (i, f, diags) in waiting {
            let generated =
                std::sync::Arc::make_mut(sigs.generated.get_or_insert_with(Default::default));
            generated.waiting.entry(i).or_default().push(f);
            generated.postponed.extend(diags);
        }
        sigs.diags.extend(errors);
    }
    if !registrations.is_empty() && sigs.diags.iter().all(|(_, d)| d.is_warning()) {
        let registry = &mut sigs.registered_derives;
        for (interface, entry) in registrations {
            let Some(&(_, shape, imp, _, source)) = definitions.get(&entry) else {
                continue;
            };
            registry.insert(
                interface,
                Registered {
                    entry,
                    shape,
                    source,
                    implementation: imp.index(),
                    output: dynamic.get(&entry).cloned(),
                },
            );
        }
    }
    if macros.is_empty() && sigs.registered_derives.is_empty() {
        sigs.aliases = aliases;
        return;
    }
    let mut pending = Vec::new();
    let mut claims = FastMap::default();
    let world = &reader.unrecorded().world;
    for subject in sigs.pending_adts() {
        let item = world.item(subject);
        // Only a successfully installed record can acquire its evaluated
        // implementation. The lexical constructor determines the trait,
        // independently of registrations and of the spelling at the use.
        for attached in world.attached_implementations(item.file) {
            if item.name.as_str() != attached.name.as_ref() {
                continue;
            }
            let req = attached.request;
            let bound = reader.node(req.file, req.bound);
            let mut owners = helpers.iter().filter_map(|&helper| {
                let output = dynamic.get(&helper)?;
                let members::Output::Trait { sites, .. } = output else {
                    return None;
                };
                sites
                    .iter()
                    .any(|(site, _, _)| site == &attached.site)
                    .then_some((helper, output))
            });
            let Some((entry, output)) = owners.next().filter(|_| owners.next().is_none()) else {
                reject(
                    sigs,
                    req.file,
                    bound,
                    "invalid generated implementation",
                    "expected one checked trait constructor",
                );
                continue;
            };
            let path =
                crate::typed_out::fn_path(reader.unrecorded(), sigs, sigs.fn_of_item[&entry]);
            if !sigs.bind_output(subject, path, attached.clone()) {
                reject(
                    sigs,
                    req.file,
                    bound,
                    "duplicate generated implementation",
                    "the same implementation was returned twice",
                );
                continue;
            }
            sigs.defer_members(members::Request {
                subject,
                entry,
                file: req.file,
                bound: req.bound,
                origin: reader.item(req.entry).file,
                output: Some(output.clone()),
                count_method: None,
            });
        }
        let (file, node) = world.attributed(subject);
        let Some(list) = reader.node(file, node).child(K::Bounds) else {
            continue;
        };
        for bound in list.children().filter(|b| b.kind() == K::Bound) {
            let Some(path) = bound.child(K::PathType) else {
                continue;
            };
            let Some(Def::Item(id)) = last_segment(path).and_then(|t| reader.def(file, t.index()))
            else {
                continue;
            };
            // The registered comparison may have already supplied its
            // numbered implementation at token expansion.
            if world
                .file(file)
                .expanded_derives
                .binary_search(&bound.index())
                .is_ok()
            {
                continue;
            }
            let (id, interface, (shared, shape, imp, construction, source)) =
                if let Some(producer) = sigs.registered_derives.get(&id) {
                    if let Some(output) = &producer.output {
                        dynamic
                            .entry(producer.entry)
                            .or_insert_with(|| output.clone());
                    }
                    let imp = reader.node(producer.source, producer.implementation);
                    (
                        producer.entry,
                        Some(id),
                        (None, producer.shape, imp, None, producer.source),
                    )
                } else {
                    if reader.item(id).kind != ItemKind::Macro || headers.contains(&id) {
                        continue;
                    }
                    let Some(&definition) = definitions.get(&id) else {
                        reject(
                            sigs,
                            file,
                            bound,
                            "a derive needs a declaring macro",
                            "expected an implementation",
                        );
                        continue;
                    };
                    (id, traits.get(&id).copied(), definition)
                };
            let adt = &sigs.adts[&subject];
            if !shape.accepts(adt.kind) {
                let expected = match shape {
                    Subject::Struct => "a struct",
                    Subject::Enum => "an enum",
                    Subject::Either => "a struct or enum",
                };
                reject(
                    sigs,
                    file,
                    bound,
                    &format!("{} is derived for {expected}", path.text(reader.text(file))),
                    "this declaration has a different kind",
                );
                continue;
            }
            // Fixed and computed implementations can have options but
            // neither signature accepts a parameter for chosen derives.
            if let Some(arg) = proverb_resolve::macro_code::nested_derives(bound, reader.text(file))
            {
                reject(
                    sigs,
                    file,
                    arg,
                    &format!("{} takes no derives", reader.item(id).name),
                    "this macro has no `ConstArray<Trait>` parameter",
                );
                continue;
            }
            if construction.is_some_and(|plan| plan.consumes)
                && (adt.tuple
                    || adt.foreign
                    || adt.fields.iter().any(|f| {
                        f.logical || reader.listed_in_spec(subject, &f.name) == Some(false)
                    })
                    || reader
                        .node(file, node)
                        .subtree()
                        .any(|n| n.kind() == K::DotDot))
            {
                reject(
                    sigs,
                    file,
                    bound,
                    "cannot rebuild these fields",
                    "expected a named struct with visible runtime fields",
                );
                continue;
            }
            let requirements = subject_requirements(reader, id);
            if requirements
                .as_ref()
                .is_some_and(|s| s.requires_derived_model(reader, reader.item(id).file))
                && written_model(sigs, subject)
            {
                let name = &reader.item(subject).name;
                reject(
                    sigs,
                    file,
                    bound,
                    &format!("{name} does not have the derived model"),
                    "this macro requires `DerivedModel`",
                );
                continue;
            }
            if adt.not_discard && !requirements.is_some_and(|s| s.maybe_linear) {
                reject(
                    sigs,
                    file,
                    bound,
                    "the declaring macro requires a Discard subject",
                    "this type is linear",
                );
                continue;
            }
            if adt.logical
                || adt.phantom
                || !adt.indices.is_empty()
                || bound.child(K::Bang).is_some()
                || (bound.child(K::DeriveArgs).is_some()
                    && construction.is_none()
                    && !dynamic.contains_key(&id))
                || last_args(path).is_some()
            {
                reject(
                    sigs,
                    file,
                    bound,
                    "this fixed implementation expects a runtime subject with no indices",
                    "expected a runtime subject and no derive arguments",
                );
                continue;
            }
            let of = if let Some(of) = shared {
                of
            } else {
                if !adt.generics.is_empty()
                    && !matches!(dynamic.get(&id), Some(members::Output::Trait { .. }))
                {
                    reject(
                        sigs,
                        file,
                        bound,
                        "this observation needs a concrete receiver",
                        "expected a non-generic struct",
                    );
                    continue;
                }
                let output = dynamic.get(&id);
                // Even an unused method may have a producer that returns Err.
                // Its signature can be reserved, but publication needs success.
                let fixed_inputs = construction.is_some() && {
                    let f = &sigs.fns[sigs.fn_of_item[&id].0 as usize];
                    bound.child(K::DeriveArgs).is_some()
                        || !f.bounds.is_empty()
                        || f.params.len() > 1
                        || crate::templates::result_payload(reader.std(), sigs, f.ret).is_some()
                };
                let counted = construction.is_some()
                    && imp
                        .child(K::ItemList)
                        .and_then(single)
                        .and_then(generated::result_count)
                        .is_some();
                if output.is_some() || (fixed_inputs && !counted) {
                    sigs.defer_members(members::Request {
                        subject,
                        entry: id,
                        file,
                        bound: bound.index(),
                        origin: source,
                        output: output.cloned(),
                        count_method: None,
                    });
                    if output.is_some() {
                        continue;
                    }
                }
                let args = sigs.interner.mk_list(&[]);
                let ty = sigs.interner.mk(Kind::Adt(subject, args));
                let of = ImplId(sigs.impls.unrecorded().len() as u32);
                implementation_with(reader, sigs, &aliases, source, imp, vec![], Some(ty));
                // Coherence visits every provisional row, including on
                // a failed batch. Keep its trait index complete even if
                // a later use or the uniqueness check below fails.
                if interface.is_some() {
                    sigs.index_impl(of.0 as usize);
                }
                if sigs
                    .tag_generated(
                        reader.unrecorded(),
                        subject,
                        id,
                        of,
                        false,
                        (file, bound.index()),
                    )
                    .is_none()
                {
                    reject(
                        sigs,
                        file,
                        bound,
                        "could not identify this implementation uniquely",
                        "a subject may use the same declaring macro only once",
                    );
                    continue;
                }
                if counted {
                    let [method] = sigs.impls[of.0 as usize].methods.as_slice() else {
                        reject(
                            sigs,
                            file,
                            bound,
                            "invalid count reservation",
                            "expected one method",
                        );
                        continue;
                    };
                    sigs.defer_members(members::Request {
                        subject,
                        entry: id,
                        file,
                        bound: bound.index(),
                        origin: source,
                        output: None,
                        count_method: Some(*method),
                    });
                }
                if construction.is_some() {
                    sigs.record_method_entry(of, sigs.fn_of_item[&id]);
                }
                for &fid in &sigs.impls[of.0 as usize].methods {
                    sigs.fns[fid.0 as usize].visibility_file = file;
                }
                of
            };
            if let Some(interface) = interface {
                // Collect a concrete trait implementation. In particular
                // no blanket impl of X for every S may enter the index.
                sigs.register_derived_bound(file, bound.index(), interface, of);
                continue;
            }
            for &fid in &sigs.impls[of.0 as usize].methods {
                let name = sigs.fns.name(fid.0 as usize);
                let written = sigs.impls_of.get(&subject).into_iter().flatten().any(|i| {
                    let imp = &sigs.impls[i.0 as usize];
                    imp.interface.is_none()
                        && (imp
                            .methods
                            .iter()
                            .any(|m| sigs.fns.name(m.0 as usize) == name)
                            || imp.consts.iter().any(|c| c.name == name))
                });
                if written || claims.insert((subject, name.to_owned()), of).is_some() {
                    sigs.diags.push((
                        file,
                        Diagnostic::new(
                            codes::METHOD_CLASH,
                            format!("the derive would declare `{name}` twice"),
                            bound.span(),
                            "this name already belongs to the subject",
                        ),
                    ));
                }
            }
            pending.push((subject, of));
        }
    }
    sigs.aliases = aliases;
    if sigs.diags.iter().any(|(_, d)| !d.is_warning()) {
        return;
    }
    // Include each definition in the recorded lookup set of its
    // subject. A removed use must change that set, even to empty.
    for (subject, of) in pending {
        insert_impl(sigs.impls_of.entry(subject).or_default(), of);
        let names = sigs.adt_methods.entry(subject).or_default();
        for &id in &sigs.impls[of.0 as usize].methods {
            let name = sigs.fns.name(id.0 as usize).to_owned();
            names.entry(name).or_default().push((of, (id, None)));
        }
    }
}
