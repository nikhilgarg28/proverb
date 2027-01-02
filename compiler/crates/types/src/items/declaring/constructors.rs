//! Reserve a method header with typed operands. Only the output quote
//! has a structural grammar here. Checking and executing the producer
//! belongs to the ordinary private program.
use super::*;
use crate::items::generated::MethodBody;

pub(super) struct Plan {
    pub quote: u32,
    pub literal: u32,
    pub body: MethodBody,
}

fn self_path(path: Node<'_>) -> Option<()> {
    let seg = single(path)?;
    (seg.kind() == K::PathSeg
        && seg.child(K::SelfUpper).is_some()
        && seg.child(K::GenericArgs).is_none())
    .then_some(())
}

/// A parameter's splice resolves to the outer handle. Its token
/// becomes the identity of the local in the generated method.
pub(in crate::items) fn parameter_token(param: Node<'_>) -> Option<Node<'_>> {
    let path = single(param.child(K::Splice)?)?;
    let name = single(path)?.only_child()?;
    (path.kind() == K::PathExpr && name.kind() == K::Ident).then_some(name)
}

fn subject(reader: &Reader<'_>, file: FileId, path: Node<'_>, decl: u32) -> Option<()> {
    let name = single(path)?.only_child()?;
    matches!(reader.def(file,name.index()), Some(Def::Local(l))
        if l.kind == LocalKind::Generic && l.decl == decl)
    .then_some(())
}

/// After reservation a concrete implementation no longer has the
/// producer's generic parameter. A reference to the exact binder that
/// names the quoted impl's target still denotes its concrete Self.
pub(in crate::items) fn subject_alias(
    reader: &Reader<'_>,
    file: FileId,
    at: Node<'_>,
    decl: u32,
) -> bool {
    let Some(imp) = std::iter::successors(at.parent(), |p| p.parent())
        .find(|p| matches!(p.kind(), K::ImplItem | K::TemplateExpr))
    else {
        return false;
    };
    imp.kind() == K::ImplItem
        && imp.parent().is_some_and(|p| p.kind() == K::TemplateExpr)
        && imp
            .children()
            .filter(|p| is_type_node(p.kind()))
            .last()
            .is_some_and(|target| {
                target.kind() == K::PathType && subject(reader, file, target, decl).is_some()
            })
}

/// Constructors are independent of the control flow and variables that
/// transport their values. Do not descend by matching particular statements.
pub(super) fn quotations(block: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    block
        .subtree()
        .filter(|n| n.kind() == K::TemplateExpr && n.child(K::ImplItem).is_some())
}

pub(super) fn parameter_operands(member: Node<'_>) -> Option<Vec<u32>> {
    // A whole initializer sequence is placed by the constructor path.
    // Otherwise consuming receivers are ordinary method binders too.
    if consuming_receiver(member).is_some()
        && member.child(K::Block).and_then(initializer_tail).is_some()
    {
        return None;
    }
    member
        .child(K::Params)?
        .children()
        .filter(|p| !p.is_token())
        .enumerate()
        .map(|(i, p)| {
            let receiver = i == 0 && p.kind() == K::SelfParam;
            if !(receiver || p.kind() == K::Param) || p.child(K::DotDot).is_some() {
                return None;
            }
            if let Some(splice) = p.child(K::Splice) {
                parameter_token(p)?;
                return Some(splice.index());
            }
            // Written binders are identified by the same declaration
            // tokens used by resolution and ordinary method signatures.
            if receiver {
                if p.child(K::Mut).is_some() || p.child(K::Colon).is_some() {
                    return None;
                }
                Some(p.child(K::SelfLower)?.index())
            } else {
                Some(p.child(K::Ident)?.index())
            }
        })
        .collect()
}

pub(super) fn has_header(quote: Node<'_>) -> Option<()> {
    if members::list_body(quote).is_some() {
        return Some(());
    }
    let member = single(quote.child(K::ImplItem)?.child(K::ItemList)?)?;
    if (computed_method(member) || member.child(K::Params)?.children().all(|n| n.is_token()))
        && parameter_operands(member).is_some()
    {
        return Some(());
    }
    consuming_receiver(member)?;
    initializer_tail(member.child(K::Block)?).map(|_| ())
}

/// A single checked signature reserves the public shape of every
/// possible result. Type identity alone loses how places are returned.
#[derive(PartialEq)]
struct Header {
    name: String,
    visibility: Vis,
    computed_count: bool,
    receiver: Option<Mode>,
    parameters: Vec<(Ty, Mode, bool)>,
    // Initializer plans return the abstract subject implicitly.
    result: Option<(Ty, Mode, Vec<Mode>)>,
}

struct Reservation<'r> {
    header: Header,
    method: FnSig,
    first: Node<'r>,
    plans: Vec<Plan>,
}

fn reserve<'r>(
    reader: &Reader<'r>,
    file: FileId,
    block: Node<'r>,
    parameter: u32,
    mut check: impl FnMut(Node<'r>) -> FnSig,
) -> Option<Reservation<'r>> {
    let mut first = None;
    let mut plans = Vec::new();
    for quote in quotations(block) {
        let imp = single(quote)?;
        if imp.kind() != K::ImplItem
            || imp.child(K::Generics).is_some()
            || imp.child(K::For).is_some()
            || imp.child(K::WhereClause).is_some()
        {
            return None;
        }
        let ty = imp.child(K::PathType)?;
        if last_args(ty).is_some() || ty.child(K::ValueArgs).is_some() {
            return None;
        }
        subject(reader, file, ty, parameter)?;
        let member = single(imp.child(K::ItemList)?)?;
        if member.kind() != K::FnItem
            || member.child(K::Logic).is_some()
            || member.child(K::Extern).is_some()
            || member.children().any(|c| {
                !c.is_token() && !matches!(c.kind(), K::Vis | K::Params | K::Ret | K::Block)
            })
        {
            return None;
        }
        let method = check(member);
        let plan = plan(reader, file, quote, member, parameter, &method)?;
        let header = Header {
            name: member.child(K::Ident)?.text(reader.text(file)).to_owned(),
            computed_count: generated::result_count(member).is_some(),
            visibility: reader.unrecorded().world.visibility_of(file, member),
            receiver: method.receiver.map(|r| r.0),
            parameters: method
                .params
                .iter()
                .map(|p| (p.ty, p.mode, p.mutable))
                .collect(),
            result: plan
                .body
                .expression()
                .map(|_| (method.ret, method.ret_mode, method.ret_places.clone())),
        };
        if let Some((prev, _, _)) = &first {
            if *prev != header {
                return None;
            }
        } else {
            first = Some((header, method, imp));
        }
        plans.push(plan);
    }
    let (header, method, first) = first?;
    Some(Reservation {
        header,
        method,
        first,
        plans,
    })
}

fn consuming_receiver(member: Node<'_>) -> Option<Node<'_>> {
    let receiver = single(member.child(K::Params)?)?;
    (receiver.kind() == K::SelfParam && receiver.children().count() == 1).then_some(receiver)
}

use crate::templates::initializers::sequence as list;

// A whole initializer sequence is an operand of the constructor.
// It cannot be checked as an expression splice just because the
// parameter list also fits the ordinary expression method grammar.
fn initializer_tail(block: Node<'_>) -> Option<Node<'_>> {
    let literal = tail(block)?;
    (literal.kind() == K::StructExpr && list(literal).is_some()).then_some(literal)
}

/// A struct expression over the resolved subject with a single whole
/// sequence. A bare splice in an unrelated struct must still be rejected.
pub(crate) fn subject_initializer<'a>(
    reader: &Reader<'_>,
    file: FileId,
    literal: Node<'a>,
    f: &FnSig,
) -> Option<Node<'a>> {
    let hole = list(literal)?;
    let [parameter] = f.generics.as_slice() else {
        return None;
    };
    let path = literal.child(K::PathExpr)?;
    if self_path(path).is_none() {
        subject(reader, file, path, parameter.decl)?;
        // In a separate fragment the impl is not an ancestor. Only the
        // resolved subject parameter can carry DerivedModel.
        if parameter.requires_derived_model(reader, file) {
            return Some(hole);
        }
    }
    if !subject_alias(reader, file, path, parameter.decl) {
        return None;
    }
    Some(hole)
}

pub(super) fn plan(
    reader: &Reader<'_>,
    file: FileId,
    quote: Node<'_>,
    member: Node<'_>,
    subject_parameter: u32,
    method: &FnSig,
) -> Option<Plan> {
    let block = member.child(K::Block)?;
    if let Some(splices) = parameter_operands(member) {
        let receiver = if method.receiver.is_some() {
            Some(method.self_ty?)
        } else {
            None
        };
        if splices.len() != method.params.len() + usize::from(receiver.is_some()) {
            return None;
        }
        let parameters = splices
            .into_iter()
            .zip(
                receiver
                    .into_iter()
                    .chain(method.params.iter().map(|p| p.ty)),
            )
            .collect();
        return Some(Plan {
            quote: quote.index(),
            literal: block.index(),
            body: MethodBody::Expression {
                parameters,
                block: block.index(),
                result: method.ret,
                mode: method.ret_mode,
                places: method.ret_places.clone(),
            },
        });
    }
    let literal = tail(block)?;
    let receiver = consuming_receiver(member)?;
    self_path(single(member.child(K::Ret)?)?)?;
    if literal.kind() != K::StructExpr
        || literal.child(K::DotDot).is_some()
        || literal.children().filter(|n| !n.is_token()).count() != 2
    {
        return None;
    }
    let name = literal.child(K::PathExpr)?;
    if self_path(name).is_none() {
        subject(reader, file, name, subject_parameter)?;
    }
    list(literal)?;
    let implicit = receiver.child(K::SelfLower);
    let me = implicit.or_else(|| parameter_token(receiver))?;
    Some(Plan {
        quote: quote.index(),
        literal: literal.index(),
        body: MethodBody::Initializers {
            receiver: me.index(),
            implicit: implicit.is_some(),
        },
    })
}

/// Collect each constructor at its definition. Neither declaration discovery
/// nor checking depends on a particular caller or the number of derives.
struct Definition<'r> {
    file: FileId,
    first: Node<'r>,
    header: Option<Header>,
    sites: Vec<(std::sync::Arc<str>, u32)>,
}

#[derive(Default)]
pub(super) struct Catalog<'r> {
    definitions: FastMap<ItemId, Definition<'r>>,
    edges: FastMap<ItemId, Vec<ItemId>>,
}

impl<'r> Catalog<'r> {
    pub(super) fn collect(
        reader: &Reader<'r>,
        sigs: &mut Sigs,
        aliases: &crate::record::ItemTable<(FileId, u32)>,
        functions: &mut Vec<FnSig>,
    ) -> Self {
        let mut catalog = Self::default();
        for index in 0..sigs.macro_fns.len() {
            let ordinal = sigs.macro_fns[index];
            let f = &sigs.fns[ordinal];
            let output =
                crate::templates::result_payload(reader.std(), sigs, f.ret).unwrap_or(f.ret);
            let Kind::Adt(item, args) = sigs.interner.global_kind(output) else {
                continue;
            };
            if !reader.unrecorded().world.is_lang(item, "macros.impl") {
                continue;
            }
            let [param] = f.generics.as_slice() else {
                continue;
            };
            let [ty] = sigs.interner.global_list(args) else {
                continue;
            };
            if param.kind != GenericKind::Type
                || !matches!(sigs.interner.global_kind(*ty), Kind::Param(0))
            {
                continue;
            }
            let file = f.file;
            let Some(id) = sigs.identities.item_at(file, f.node) else {
                continue;
            };
            let Some(block) = reader.node(file, f.node).child(K::Block) else {
                continue;
            };
            let parameter = param.decl;
            let generics = f.generics.clone();
            let receiver = sigs.interner.mk(Kind::Param(0));
            let owner = FnId(ordinal as u32);
            let path = crate::typed_out::fn_path(reader.unrecorded(), sigs, owner);
            // A list quotation publishes its members only after evaluation.
            // Reserve it here even when its owner is an ordinary helper.
            if let Some(lists) = quotations(block)
                .map(|quote| {
                    let imp = single(quote)?;
                    if imp.child(K::Generics).is_some()
                        || imp.child(K::For).is_some()
                        || imp.child(K::WhereClause).is_some()
                    {
                        return None;
                    }
                    subject(reader, file, imp.child(K::PathType)?, parameter)?;
                    Some((quote, imp, members::list_body(quote)?))
                })
                .collect::<Option<Vec<_>>>()
                && let Some(&(_, first, _)) = lists.first()
            {
                let mut sites = Vec::with_capacity(lists.len());
                for (slot, (quote, imp, body)) in lists.into_iter().enumerate() {
                    let name: std::sync::Arc<str> = format!("{path}::$members{slot}").into();
                    sigs.record_impl_quote(file, quote, owner, body, name.clone());
                    sites.push((name, imp.index()));
                }
                catalog.definitions.insert(
                    id,
                    Definition {
                        file,
                        first,
                        sites,
                        header: None,
                    },
                );
                continue;
            }
            let Some(Reservation {
                header,
                method,
                first,
                plans,
            }) = reserve(reader, file, block, parameter, |member| {
                function_signature(
                    reader,
                    sigs,
                    aliases,
                    file,
                    member,
                    &generics,
                    Some(receiver),
                    None,
                    None,
                    None,
                )
            })
            else {
                continue;
            };
            let mut sites = Vec::with_capacity(plans.len());
            for (slot, plan) in plans.iter().enumerate() {
                let name: std::sync::Arc<str> = format!("{path}::$implementation{slot}").into();
                sigs.record_impl_quote(
                    file,
                    reader.node(file, plan.quote),
                    owner,
                    plan.body.clone(),
                    name.clone(),
                );
                sites.push((name, plan.literal));
            }
            let plan = &plans[0];
            sigs.record_method_body(file, plan.literal, plan.body.clone(), owner);
            functions.push(method);
            catalog.definitions.insert(
                id,
                Definition {
                    file,
                    first,
                    sites,
                    header: Some(header),
                },
            );
        }
        catalog
    }

    /// A declaration can reach quotes through helpers. Inspect each
    /// definition once and keep the same evaluation edges for reservation.
    /// The resolver separates generated calls from the code in splices.
    pub(super) fn check_tier(&mut self, reader: &Reader<'r>, sigs: &mut Sigs, entry: ItemId) {
        let mut todo = vec![entry];
        while let Some(id) = todo.pop() {
            if self.edges.contains_key(&id) {
                continue;
            }
            let mut next = vec![];
            if let Some(body) = reader.unrecorded().expression_body(id) {
                for usage in body.templates.iter().flat_map(|q| &q.generated) {
                    let Def::Item(callee) = usage.def else {
                        continue;
                    };
                    if reader.item(callee).kind != ItemKind::Macro {
                        continue;
                    }
                    let name = reader.node(body.file, usage.at);
                    // A derive attribute may name a macro. Only a
                    // resolved invocation is forbidden in a template.
                    if std::iter::successors(Some(name), |n| n.parent())
                        .take_while(|n| n.kind() != K::TemplateExpr)
                        .any(|call| {
                            call.kind() == K::BangExpr
                                && crate::check::first_expr(call)
                                    .and_then(last_segment)
                                    .is_some_and(|word| word.index() == usage.at)
                        })
                    {
                        reject(
                            sigs,
                            body.file,
                            name,
                            "a template of a declaring macro contains no use of a macro",
                            "macro call in a declaration template",
                        );
                    }
                }
                next.extend(body.evaluation.into_iter().filter_map(|u| match u.def {
                    Def::Item(other) if sigs.code_helpers.contains(&other) => Some(other),
                    _ => None,
                }));
            }
            todo.extend(next.iter().rev().copied());
            self.edges.insert(id, next);
        }
    }

    pub(super) fn reachable(&self, entry: ItemId) -> Vec<ItemId> {
        let mut seen = proverb_syntax::hash::FastSet::default();
        let mut todo = vec![entry];
        let mut order = Vec::new();
        while let Some(id) = todo.pop() {
            if seen.insert(id) {
                order.push(id);
                if let Some(next) = self.edges.get(&id) {
                    todo.extend(next.iter().rev().copied());
                }
            }
        }
        order
    }

    /// Follow resolved evaluation reads, including those in splices. Never
    /// authorize a constructor just because a quoted method mentions it.
    /// A recursive helper contributes its sites once. All possible results
    /// must have a common header before ordinary method lookup can proceed.
    pub(super) fn header(&self, sigs: &mut Sigs, entry: ItemId) -> Option<(Node<'r>, Template)> {
        let producer = *sigs.fn_of_item.get(&entry)?;
        let mut owners = Vec::new();
        let mut header = None;
        for id in self.reachable(entry) {
            self.edges.get(&id)?;
            if let Some(def) = self.definitions.get(&id) {
                // A placed method currently owns a single source tree.
                let signature = def.header.as_ref().map(|h| (def.file, h));
                if header.is_some_and(|h| h != signature) {
                    return None;
                }
                header = Some(signature);
                owners.push(def);
            }
        }
        let first = *owners.first()?;
        let Some(method) = &first.header else {
            let sites = owners
                .iter()
                .flat_map(|d| {
                    d.sites
                        .iter()
                        .map(move |(name, at)| (name.clone(), d.file, *at))
                })
                .collect();
            return Some((first.first, Template::Members(first.file, sites)));
        };
        for owner in owners {
            for (name, literal) in &owner.sites {
                sigs.record_impl_site(producer, name.clone(), *literal);
            }
        }
        Some((
            first.first,
            Template::Construction(
                first.file,
                Construction {
                    consumes: method.result.is_none(),
                },
            ),
        ))
    }
}
