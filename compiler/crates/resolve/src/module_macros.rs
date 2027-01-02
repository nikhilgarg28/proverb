//! Headers of a declaring macro with closed item templates.
//!
//! Resolve the code needed for the names against the written program.
//! After validating the program once, evaluate the splices without name
//! lookup and append the already parsed nodes at the use. A later pass
//! sees ordinary declarations, also in forward references.
//! Names and entry lists can be assembled from typed local fragments.

mod fallible;
mod fragments;
pub use fragments::Record;
mod functions;
pub mod records;
mod written;
use fragments::{Kind as ResultKind, Outputs, Piece, Pieces, Replacement};

use crate::{Def, FileId, ItemId, LocalKind, Uses, World, codes};
use proverb_syntax::{
    Diagnostic, Expansion, Kind as K, Node, Origin, SourceText, Span,
    expansion::Assembly,
    hash::{FastMap, FastSet},
};
use std::collections::BTreeMap;

/// Syntax hint only. `definition` also requires the resolved language item.
pub(crate) fn candidate(n: Node<'_>, text: &str) -> bool {
    n.kind() == K::MacroInvocation
        || (n.kind() == K::MacroItem
            && n.child(K::Ret).is_some_and(|ret| {
                let Some(s) = one(ret).and_then(segment) else {
                    return false;
                };
                let header = |s: Node<'_>| {
                    s.child(K::Ident)
                        .is_some_and(|t| matches!(t.text(text), "Struct" | "Enum" | "Items" | "Fn"))
                };
                header(s)
                    || (s.child(K::Ident).is_some_and(|n| n.text(text) == "Result")
                        && s.child(K::GenericArgs)
                            .and_then(|a| a.child(K::PathType))
                            .and_then(segment)
                            .is_some_and(header))
            }))
}

fn one(n: Node<'_>) -> Option<Node<'_>> {
    let mut children = n.children().filter(|child| !child.is_token());
    let child = children.next()?;
    children.next().is_none().then_some(child)
}

fn operands(n: Node<'_>) -> Option<(Node<'_>, Node<'_>)> {
    let mut nodes = n.children().filter(|x| !x.is_token());
    let pair = (nodes.next()?, nodes.next()?);
    nodes.next().is_none().then_some(pair)
}

fn segment(n: Node<'_>) -> Option<Node<'_>> {
    n.children().filter(|c| c.kind() == K::PathSeg).last()
}

fn binding(uses: &Uses, path: Node<'_>) -> Option<Def> {
    uses.def(segment(path)?.child(K::Ident)?.index())
}

fn item(uses: &Uses, path: Node<'_>) -> Option<ItemId> {
    match binding(uses, path)? {
        Def::Item(id) => Some(id),
        _ => None,
    }
}

fn literal(t: Node<'_>, text: &str) -> Option<String> {
    if t.kind() != K::Lit {
        return None;
    }
    let raw = t.child(K::Str)?.text(text);
    raw.starts_with('"')
        .then(|| proverb_syntax::lex::string_value(raw))?
}

#[derive(Clone, Copy)]
enum Input {
    None,
    Name(u32),
    Function(functions::Parameter),
    Subject {
        kind: Option<K>,
        value: u32,
        formal: u32,
        choices: bool,
    },
}

struct Definition<'a> {
    input: Input,
    outputs: Outputs<'a>,
    refusals: Vec<fallible::Refusal>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Part {
    Text(String),
    FunctionName,
    Input,
    Member,
}

struct Header<'a> {
    text: &'a SourceText,
    decl: Node<'a>,
    name: Node<'a>,
    // Store concatenation in source order
    // so nested calls need no intermediate strings at instantiation.
    parts: Vec<Part>,
    // Origin of the declaration whose .ty supplied this implementation.
    receiver: Option<u32>,
    changes: Vec<fragments::Change<'a>>,
    members: Option<(Node<'a>, Pieces<'a>)>,
}

fn parameter(w: &World, uses: &Uses, decl: Node<'_>) -> Option<Input> {
    let params = decl.child(K::Params)?;
    let generics = decl.child(K::Generics);
    if params.children().all(|c| c.is_token()) {
        return generics.is_none().then_some(Input::None);
    }
    if generics.is_none()
        && let Some(p) = functions::Parameter::read(w, uses, params)
    {
        return Some(Input::Function(p));
    }
    let mut written = params.children().filter(|n| !n.is_token());
    let arg = written.next()?;
    let choices = if let Some(param) = written.next() {
        let array = one(param)?;
        let element = one(segment(array)?.child(K::GenericArgs)?)?;
        if written.next().is_some()
            || param.kind() != K::Param
            || param.child(K::Mut).is_some()
            || param.child(K::Amp).is_some()
            || param.child(K::DotDot).is_some()
            || array.kind() != K::PathType
            || element.kind() != K::PathType
            || segment(element)?.child(K::GenericArgs).is_some()
            || !w.is_lang(item(uses, array)?, "macros.const_array")
            || !w.is_lang(item(uses, element)?, "macros.trait")
        {
            return None;
        }
        true
    } else {
        false
    };
    let ty = arg.child(K::PathType)?;
    let id = item(uses, ty)?;
    if arg.kind() != K::Param
        || arg.child(K::Mut).is_some()
        || arg.child(K::Amp).is_some()
        || ty.child(K::ValueArgs).is_some()
        || arg
            .children()
            .any(|n| !n.is_token() && n.kind() != K::PathType)
    {
        return None;
    }
    let at = arg.child(K::Ident)?.index();
    let args = segment(ty)?.child(K::GenericArgs);
    if !choices && w.is_lang(id, "macros.name") && args.is_none() && generics.is_none() {
        return Some(Input::Name(at));
    }
    let generic = one(generics?)?;
    let parameter = one(args?)?;
    if generic.kind() != K::GenericParam
        || generic.only_child()?.kind() != K::Ident
        || parameter.kind() != K::PathType
        || segment(parameter)?.child(K::GenericArgs).is_some()
        || !matches!(binding(uses, parameter)?, Def::Local(l)
            if l.kind == LocalKind::Generic && l.decl == generic.child(K::Ident)?.index())
    {
        return None;
    }
    let kind = if w.is_lang(id, "macros.struct") {
        Some(K::StructItem)
    } else if w.is_lang(id, "macros.enum") {
        Some(K::EnumItem)
    } else if w.is_lang(id, "macros.decl") {
        None
    } else {
        return None;
    };
    Some(Input::Subject {
        kind,
        value: at,
        formal: generic.child(K::Ident)?.index(),
        choices,
    })
}

/// This is the name-valued subset of ordinary expressions. Check both
/// arguments and the identity of `concat` even for unused definitions.
fn spelling(
    w: &World,
    uses: &Uses,
    input: Input,
    iteration: Option<fragments::Binding>,
    text: &str,
    expr: Node<'_>,
) -> Option<Vec<Part>> {
    let mut parts = vec![];
    let mut stack = vec![expr];
    while let Some(t) = stack.pop() {
        let local = |path: Node<'_>, at| {
            matches!(binding(uses,path),
            Some(Def::Local(l)) if l.kind == LocalKind::Param && l.decl == at)
                && segment(path).is_some_and(|s| s.child(K::GenericArgs).is_none())
        };
        match t.kind() {
            K::Lit => parts.push(Part::Text(literal(t, text)?)),
            K::FieldExpr if matches!(input, Input::Function(p) if p.field(uses,text,t,"name")) => {
                parts.push(Part::FunctionName)
            }
            K::PathExpr if matches!(input,Input::Name(at) | Input::Function(functions::Parameter { name: Some(at), .. }) if local(t,at)) => {
                parts.push(Part::Input)
            }
            K::FieldExpr
                if matches!(input, Input::Subject { value: at, .. }
                if t.child(K::Ident)?.text(text) == "name" && local(t.child(K::PathExpr)?,at)) =>
            {
                parts.push(Part::Input)
            }
            K::FieldExpr if iteration.is_some_and(|b| b.property(uses, text, t, "name")) => {
                parts.push(Part::Member)
            }
            K::CallExpr => {
                let f = t.child(K::PathExpr)?;
                if !w.is_lang(item(uses, f)?, "macros.concat")
                    || segment(f)?.child(K::GenericArgs).is_some()
                {
                    return None;
                }
                let mut args = t.child(K::Args)?.children().filter(|n| !n.is_token());
                let a = args.next()?;
                let b = args.next()?;
                if args.next().is_some() {
                    return None;
                }
                stack.push(b);
                stack.push(a);
            }
            _ => return None,
        }
    }
    Some(parts)
}

fn result_kind(w: &World, id: ItemId) -> Option<ResultKind> {
    if w.is_lang(id, "macros.struct") {
        Some(ResultKind::One(K::StructItem))
    } else if w.is_lang(id, "macros.enum") {
        Some(ResultKind::One(K::EnumItem))
    } else if w.is_lang(id, "macros.fn") {
        Some(ResultKind::One(K::FnItem))
    } else if w.is_lang(id, "macros.items") {
        Some(ResultKind::Items)
    } else {
        None
    }
}

fn definition<'a>(
    w: &World,
    uses: &Uses,
    text: &'a SourceText,
    n: Node<'a>,
    result: ResultKind,
    fallible: bool,
) -> Option<Definition<'a>> {
    let ret = one(n.child(K::Ret)?)?;
    if ret.kind() != K::PathType
        || (!fallible && segment(ret)?.child(K::GenericArgs).is_some())
        || ret.child(K::ValueArgs).is_some()
        || n.children().any(|c| {
            !c.is_token()
                && !matches!(
                    c.kind(),
                    K::Vis | K::MacroWord | K::Generics | K::Params | K::Ret | K::Block
                )
        })
    {
        return None;
    }
    let input = parameter(w, uses, n)?;
    if matches!(input, Input::Subject { choices: true, .. }) {
        return None;
    }
    if matches!(input, Input::Function(_))
        && !matches!(result, ResultKind::One(K::FnItem) | ResultKind::Items)
    {
        return None;
    }
    if matches!(input, Input::Function(p) if p.flag.is_some()) && !fallible {
        return None;
    }
    let def = fragments::check(w, uses, text, input, n.child(K::Block)?, result, fallible)?;
    let outputs = &def.outputs;
    // A method fragment may be checked before its impl is known,
    // but a function with a receiver cannot stand at module scope.
    if outputs.iter().any(|h| {
        h.decl
            .child(K::Params)
            .is_some_and(|ps| ps.child(K::SelfParam).is_some())
    }) {
        return None;
    }
    // An implementation can precede its receiver, but the actual
    // declaration value must be returned in the very same batch.
    if outputs.iter().any(|h| h.receiver.is_some()) {
        let declarations: FastSet<_> = outputs.iter().map(|h| h.decl.index()).collect();
        if outputs
            .iter()
            .filter_map(|h| h.receiver)
            .any(|k| !declarations.contains(&k))
        {
            return None;
        }
    }
    Some(def)
}

fn primitive(uses: &Uses, t: Node<'_>) -> bool {
    t.kind() == K::PathType
        && t.only_child()
            .is_some_and(|s| s.kind() == K::PathSeg && s.only_child().is_some())
        && matches!(binding(uses,t), Some(Def::Builtin(i)) if crate::names::BUILTIN[i as usize].1 == "prim")
}

impl Definition<'_> {
    fn argument(&self, source: &str, site: Node<'_>, subject: Option<Node<'_>>) -> Option<String> {
        if let Some(decl) = subject {
            if !matches!(self.input,Input::Subject { kind, .. } if kind.is_none_or(|k| k == decl.kind()))
                || site.child(K::Bang).is_some()
                || site.child(K::DeriveArgs).is_some_and(|args| {
                    let group = crate::macro_code::nested_derives(site, source);
                    !matches!(self.input, Input::Subject { choices: true, .. })
                        || !matches!((one(args), group), (Some(a), Some(b)) if a.index() == b.index())
                })
                || segment(site.child(K::PathType)?)?
                    .child(K::GenericArgs)
                    .is_some()
            {
                return None;
            }
            return Some(decl.child(K::Ident)?.text(source).to_owned());
        }
        let call = site.child(K::BangExpr)?;
        let mut args = call.children().filter(|c| !c.is_token()).skip(1);
        let value = match self.input {
            Input::Name(_) => literal(args.next()?, source)?,
            Input::None => String::new(),
            Input::Subject { .. } | Input::Function(_) => return None,
        };
        args.next().is_none().then_some(value)
    }
}

struct Site<'a> {
    start: u32,
    arg: &'a str,
    target: Option<&'a functions::Target<'a>>,
    text: &'a SourceText,
    uses: &'a Uses,
    subject: Option<Node<'a>>,
    subject_id: Option<ItemId>,
}

/// Replay paths containing type, field or callee changes. A whole unchanged
/// subtree is copied intact. One field can occur in several parameters
/// or result positions, always in the subject's scope.
struct Project<'a, 'b, 's> {
    plan: &'b [fragments::Change<'a>],
    current: Option<Node<'s>>,
    actual: Option<Node<'s>>,
    site: &'b Site<'s>,
    text: &'a SourceText,
    out: &'b mut Assembly,
    bindings: &'b mut Bindings,
}

impl<'a> Project<'a, '_, '_> {
    fn range(
        &mut self,
        nodes: impl Iterator<Item = Node<'a>>,
        mut start: u32,
        end: u32,
    ) -> Option<()> {
        for n in nodes {
            let change = self.plan.first().filter(|t| t.root.index() < n.end_index());
            if let Some(t) = change {
                self.out.copy(self.text, start..n.span().start, []);
                if n.index() == t.root.index() {
                    self.plan = &self.plan[1..];
                    self.put(t)?;
                } else {
                    self.out.open(n);
                    self.range(n.children(), n.span().start, n.span().end)?;
                    self.out.close();
                }
            } else {
                self.out.copy(self.text, start..n.span().end, [n]);
            }
            start = n.span().end;
        }
        if start < end {
            self.out.copy(self.text, start..end, []);
        }
        Some(())
    }

    fn put(&mut self, t: &fragments::Change<'_>) -> Option<()> {
        let out = &mut *self.out;
        let bindings = &mut *self.bindings;
        let spine = match &t.how {
            Replacement::Local(decl) => {
                let name = self.site.target?.local_name(*decl);
                return out.identifier(&name).then_some(());
            }
            Replacement::Receiver => {
                return {
                    out.self_type();
                    Some(())
                };
            }
            Replacement::FieldName(name) => {
                bindings.selectors.push((out.end().1, None));
                return out.identifier(name).then_some(());
            }
            Replacement::InputSelector(i) => {
                let field = self
                    .site
                    .subject?
                    .child(K::FieldList)?
                    .children()
                    .filter(|n| n.kind() == K::Field)
                    .nth(*i as usize)?;
                bindings
                    .selectors
                    .push((out.end().1, Some(self.site.subject_id?)));
                return out
                    .identifier(field.child(K::Ident)?.text(self.site.text))
                    .then_some(());
            }
            Replacement::InputType(index) => {
                let field = self
                    .site
                    .subject?
                    .child(K::FieldList)?
                    .children()
                    .filter(|n| n.kind() == K::Field)
                    .nth(*index as usize)?;
                let actual = field.children().find(|n| n.kind().is_type_node())?;
                check_input_type(self.site, actual)?;
                let start = out.end().1;
                out.copy(
                    self.site.text,
                    actual.span().start..actual.span().end,
                    [actual],
                );
                bindings.borrowed.push(Span::new(start, out.end().1));
                return Some(());
            }
            Replacement::Selector(slot) => {
                return out
                    .identifier(&slot.spelling(self.site, self.current)?)
                    .then_some(());
            }
            Replacement::ByMode(table) => {
                return table.place(self.site.target?, self.text, out, bindings);
            }
            Replacement::Length(modes) => {
                out.length_literal(modes.count(self.site.target?).into());
                return Some(());
            }
            Replacement::Usize(value) => {
                out.length_literal(*value);
                return Some(());
            }
            Replacement::NameLiteral => {
                return out.name_literal(self.site.target?.name).then_some(());
            }
            Replacement::Signature => {
                self.site.target?.signature(out, bindings);
                return Some(());
            }
            Replacement::Function => return self.site.target?.callee(out, bindings),
            Replacement::Arguments => return self.site.target?.arguments(out),
            Replacement::Derives(entries) => {
                if entries.is_empty() {
                    return Some(());
                }
                let bounds = t.root;
                let first = bounds.child(K::Bound)?;
                let close = bounds.child(K::RParen)?;
                out.open(bounds);
                out.copy(
                    self.text,
                    bounds.span().start..first.span().start,
                    bounds.children().take_while(|n| n.index() < first.index()),
                );
                for (i, &(bound, def, caller)) in entries.iter().enumerate() {
                    if i != 0 {
                        out.comma();
                        out.space(" ");
                    }
                    let path = bound.child(K::PathType)?;
                    let text = if caller {
                        // Keep both offsets relative. A body edit can move
                        // the request and the generated suffix independently.
                        bindings.choices.push((
                            out.end().1,
                            Span::new(
                                bound.span().start - self.site.start,
                                bound.span().end - self.site.start,
                            ),
                        ));
                        self.site.text
                    } else {
                        self.text
                    };
                    bindings
                        .definitions
                        .push((out.end().1 + (path.span().start - bound.span().start), def));
                    out.copy(text, bound.span().start..bound.span().end, [bound]);
                }
                out.copy(
                    self.text,
                    close.span().start..bounds.span().end,
                    bounds.children().filter(|n| n.index() >= close.index()),
                );
                out.close();
                return Some(());
            }
            Replacement::Callee(def) => {
                bindings.definitions.push((out.end().1, *def));
                out.copy(self.text, t.root.span().start..t.root.span().end, [t.root]);
                return Some(());
            }
            Replacement::Subject => {
                // A bare subject has no argument list. A generic subject
                // needs its binders placed along with the generated item.
                if self.site.subject?.child(K::Generics).is_some() {
                    return None;
                }
                bindings
                    .definitions
                    .push((out.end().1, Def::Item(self.site.subject_id?)));
                return out.local_type(self.site.arg).then_some(());
            }
            Replacement::Type(spine) => spine,
        };
        let actual = self.actual?;
        for &(outer, inner, def) in spine {
            if let Some(id) = def {
                bindings.definitions.push((out.end().1, Def::Item(id)));
            }
            out.open(outer);
            out.copy(
                self.text,
                outer.span().start..inner.span().start,
                outer.children().take_while(|n| n.index() != inner.index()),
            );
        }
        let start = out.end().1;
        out.copy(
            self.site.text,
            actual.span().start..actual.span().end,
            [actual],
        );
        bindings.borrowed.push(Span::new(start, out.end().1));
        for &(outer, inner, _) in spine.iter().rev() {
            out.copy(
                self.text,
                inner.span().end..outer.span().end,
                outer.children().filter(|n| n.index() > inner.index()),
            );
            out.close();
        }
        Some(())
    }
}

fn render(parts: &[Part], site: &Site<'_>, current: Option<Node<'_>>) -> Option<String> {
    let mut name = String::new();
    for part in parts {
        name.push_str(match part {
            Part::Text(s) => s,
            Part::Input => site.arg,
            Part::FunctionName => site.target?.name,
            Part::Member => current?.child(K::Ident)?.text(site.text),
        });
    }
    Some(name)
}

fn check_input_type(site: &Site<'_>, actual: Node<'_>) -> Option<()> {
    for node in actual.subtree().filter(|n| !n.is_token()) {
        match node.kind() {
            K::PathType | K::TupleType | K::GenericArgs => {}
            K::PathSeg => {
                let name = node.child(K::Ident)?;
                if matches!(site.uses.def(name.index()), Some(Def::Local(_))) {
                    // A use of a generic or const parameter must
                    // wait for placement with a binder mapping.
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some(())
}

impl Header<'_> {
    fn spelling(&self, site: &Site<'_>, current: Option<Node<'_>>) -> Option<String> {
        render(&self.parts, site, current)
    }

    fn emit(
        &self,
        out: &mut Assembly,
        site: &Site<'_>,
        current: Option<Node<'_>>,
        bindings: &mut Bindings,
    ) -> Option<String> {
        let name = self.spelling(site, current)?;
        let (item, hole) = (self.decl, self.name);
        out.open(item);
        let before = item.children().take_while(|n| n.index() != hole.index());
        let cut = self
            .changes
            .partition_point(|change| change.root.index() < hole.index());
        let (prefix, remaining) = self.changes.split_at(cut);
        if prefix.is_empty() {
            out.copy(self.text, item.span().start..hole.span().start, before);
        } else {
            let mut writer = Project {
                plan: prefix,
                actual: None,
                current,
                site,
                text: self.text,
                out,
                bindings,
            };
            writer.range(before, item.span().start, hole.span().start)?;
            if !writer.plan.is_empty() {
                return None;
            }
        }
        if self.receiver.is_some() {
            // Like an opaque input this refers to a type declared in
            // the output file, even if its name hides a primitive.
            let first = out.end().1;
            if !out.local_type(&name) {
                return None;
            }
            bindings.borrowed.push(Span::new(first, out.end().1));
        } else if !out.identifier(&name) {
            return None;
        }
        let end = self
            .members
            .as_ref()
            .map_or(item.span().end, |(node, _)| node.span().start);
        let rest = item
            .children()
            .filter(|n| n.index() > hole.index() && n.span().end <= end);
        if remaining.is_empty() {
            out.copy(self.text, hole.span().end..end, rest);
        } else {
            // Pass through the subject's type without consulting its
            // representation. The subject and its output are in the
            // same file. A name can still be pending here. Generated
            // and written fields resolve it together in the final pass.
            let actual =
                current.and_then(|field| field.children().find(|n| n.kind().is_type_node()));
            if let Some(actual) = actual {
                check_input_type(site, actual)?;
            }
            let mut writer = Project {
                plan: remaining,
                actual,
                current,
                site,
                text: self.text,
                out,
                bindings,
            };
            writer.range(rest, hole.span().end, end)?;
            debug_assert!(writer.plan.is_empty());
        }
        if let Some((list, members)) = &self.members {
            let left = list.child(K::LBrace)?;
            let right = list.child(K::RBrace)?;
            let copy = |out: &mut Assembly, n: Node<'_>| {
                out.copy(self.text, n.span().start..n.span().end, [n]);
            };
            out.open(*list);
            copy(out, left);
            let mut seen = FastSet::default();
            let mut insert = |entry: &Header<'_>, member| {
                out.space(" ");
                if !seen.insert(entry.emit(out, site, member, bindings)?) {
                    return None;
                }
                if list.kind() != K::ItemList {
                    out.comma();
                }
                Some(())
            };
            for piece in members {
                match piece {
                    Piece::Fixed(h) => insert(h, None)?,
                    Piece::Selected(h, index) => {
                        let actual = site
                            .subject?
                            .child(K::FieldList)?
                            .children()
                            .filter(|n| n.kind() == K::Field)
                            .nth(*index as usize)?;
                        insert(h, Some(actual))?;
                    }
                    Piece::Each { source, body, .. } => {
                        let subject = site.subject?;
                        if *source == K::FieldList
                            && subject.child(K::Semi).is_some()
                            && subject.child(K::TupleFieldList).is_none()
                        {
                            continue;
                        }
                        for member in subject.child(*source)?.children().filter(|n| !n.is_token()) {
                            if !matches!(member.kind(), K::Field | K::Variant) {
                                return None;
                            }
                            for entry in body.iter() {
                                insert(entry, Some(member))?;
                            }
                        }
                    }
                }
            }
            out.space(" ");
            copy(out, right);
            out.close();
        }
        out.close();
        Some(name)
    }
}

/// Ranges of type splices are in output order and relative to the
/// trailing batch. They never cover a primitive in the template.
#[derive(Clone, Default)]
pub(crate) struct Scope {
    pub len: u32,
    borrowed: Box<[Span]>,
    definitions: Box<[(u32, Def)]>,
    choices: Box<[(u32, Span)]>,
    selectors: Box<[(u32, Option<ItemId>)]>,
    attached: Box<[records::Attached]>,
    demands: Box<[records::Demand]>,
}

impl World {
    pub fn record_demands(&self) -> impl Iterator<Item = &records::Demand> {
        self.module_scopes
            .values()
            .flat_map(|scope| scope.demands.iter())
    }
    pub fn attached_implementations(&self, file: FileId) -> &[records::Attached] {
        self.module_scopes
            .get(&file)
            .map_or(&[], |scope| &scope.attached)
    }

    /// A placed field token refers to its declaring subject or, for
    /// a computed slot, to the enclosing generated implementation.
    pub fn selector_owner(&self, file: FileId, token: Span) -> Option<Option<ItemId>> {
        let scope = self.module_scopes.get(&file)?;
        let at = token
            .start
            .checked_sub(self.file(file).text.len() as u32 - scope.len)?;
        let i = scope.selectors.binary_search_by_key(&at, |x| x.0).ok()?;
        Some(scope.selectors[i].1)
    }

    /// A nested derive is chosen at the request, not at the definition
    /// of the generated record or at the original field.
    pub fn chosen_derive(&self, file: FileId, bound: Span) -> Option<(Span, &str)> {
        let scope = self.module_scopes.get(&file)?;
        let file = self.file(file);
        let at = bound
            .start
            .checked_sub(file.text.len() as u32 - scope.len)?;
        let i = scope.choices.binary_search_by_key(&at, |x| x.0).ok()?;
        let offset = scope.choices[i].1;
        let origin = file.expansion.as_ref()?.origin(bound.start)?;
        let start = origin.at.start;
        Some((
            Span::new(start + offset.start, start + offset.end),
            &origin.what,
        ))
    }
}

impl Scope {
    /// Expansion records definition-site references and forwarded callees
    /// before a live session assigns the current items their stable IDs.
    pub(crate) fn renumber(&mut self, number: impl Fn(ItemId) -> ItemId) {
        for demand in &mut self.demands {
            demand.request.entry = number(demand.request.entry);
            demand.request.subject = demand.request.subject.map(&number);
            for tr in &mut std::sync::Arc::make_mut(&mut demand.requirement.site).traits {
                *tr = number(*tr);
            }
        }
        for output in &mut self.attached {
            output.request.entry = number(output.request.entry);
            output.request.subject = output.request.subject.map(&number);
        }
        for (_, owner) in &mut self.selectors {
            *owner = owner.map(&number);
        }
        for (_, def) in &mut self.definitions {
            if let Def::Item(id) | Def::Variant(id, _) = def {
                *id = number(*id);
            }
        }
    }

    pub fn definition(&self, at: u32) -> Option<Def> {
        let index = self.definitions.binary_search_by_key(&at, |x| x.0).ok()?;
        Some(self.definitions[index].1)
    }

    pub fn template(&self, at: u32) -> bool {
        let index = self.borrowed.partition_point(|span| span.end <= at);
        self.borrowed.get(index).is_none_or(|span| at < span.start)
    }
}

#[derive(Default)]
struct Bindings {
    borrowed: Vec<Span>,
    definitions: Vec<(u32, Def)>,
    choices: Vec<(u32, Span)>,
    selectors: Vec<(u32, Option<ItemId>)>,
    attached: Vec<records::Attached>,
    demands: Vec<records::Demand>,
}

#[derive(Default)]
struct Batch {
    bindings: Bindings,
    tree: Option<Assembly>,
    origins: Vec<Origin>,
}

impl Batch {
    fn install(self, w: &mut World, id: FileId) {
        let Some(batch) = self.tree else {
            if !self.bindings.demands.is_empty() {
                w.module_scopes.insert(
                    id,
                    Scope {
                        demands: self.bindings.demands.into_boxed_slice(),
                        ..Default::default()
                    },
                );
            }
            return;
        };
        let (tree, text, _) = batch.finish();
        w.module_scopes.insert(
            id,
            Scope {
                len: text.len() as u32,
                borrowed: self.bindings.borrowed.into_boxed_slice(),
                definitions: self.bindings.definitions.into_boxed_slice(),
                choices: self.bindings.choices.into_boxed_slice(),
                selectors: self.bindings.selectors.into_boxed_slice(),
                attached: self.bindings.attached.into_boxed_slice(),
                demands: self.bindings.demands.into_boxed_slice(),
            },
        );
        let file = &mut w.files[id.0 as usize];
        let start = file.text.len() as u32;
        file.parsed.tree.append_generated(&tree, start);
        file.text.extend(|whole| whole.push_str(&text));
        file.expansion
            .get_or_insert_with(|| Expansion {
                written: start,
                origins: Vec::new(),
            })
            .origins
            .extend(self.origins);
        w.declare_suffix(id, start);
    }
}

fn invalid(at: Span, reason: &str) -> Diagnostic {
    Diagnostic::new(codes::UNRESOLVED, "cannot declare this item", at, reason)
}

type Claims = FastMap<(crate::ModuleId, bool, String), (FileId, Span)>;

fn show_prior(
    w: &World,
    file: FileId,
    d: Diagnostic,
    (other, at): (FileId, Span),
    label: &str,
) -> Diagnostic {
    if file == other {
        d.also(at, label)
    } else {
        d.related(&w.file(other).source(), at, label)
    }
}

pub(super) fn expand(
    w: &mut World,
    done: usize,
    evaluator: Option<&mut dyn records::Evaluator>,
) -> Vec<(FileId, Diagnostic)> {
    if !w.module_macros {
        return Vec::new();
    }
    let files = written::discover(w, done);
    match prepare(w, files, evaluator) {
        Ok(publication) => {
            w.function_inputs = publication.work;
            for (file, batch) in publication.batches {
                batch.install(w, file);
            }
            Vec::new()
        }
        Err(errors) => errors,
    }
}

/// Only a complete set of outputs may change the caller's index.
struct Publication {
    batches: Vec<(FileId, Batch)>,
    work: crate::package::FunctionInputWork,
}

fn prepare(
    w: &World,
    files: BTreeMap<FileId, written::Written>,
    mut evaluator: Option<&mut dyn records::Evaluator>,
) -> Result<Publication, Vec<(FileId, Diagnostic)>> {
    let mut defs = FastMap::default();
    let mut evaluated = FastMap::default();
    let mut errors = vec![];
    for (&file, plan) in &files {
        let f = w.file(file);
        let names = &plan.names;
        for &written::Entry {
            id,
            result,
            fallible,
        } in &plan.entries
        {
            let n = f.parsed.tree.node(w.item(id).node);
            let ret = n.child(K::Ret).and_then(one).expect("indexed macro result");
            if fallible && fallible::valid(w, names, ret).is_none() {
                errors.push((
                    file,
                    invalid(
                        ret.span(),
                        "expected Result with a declaration and std::macros::Error",
                    ),
                ));
                continue;
            }
            if w.record_input(file, n.index())
                && evaluator.is_some()
                && matches!(
                    result,
                    ResultKind::Items | ResultKind::One(K::StructItem | K::EnumItem | K::FnItem)
                )
                && let Some(input) = parameter(w, names, n)
            {
                evaluated.insert(id, result);
                defs.insert(
                    id,
                    Definition {
                        input,
                        outputs: Vec::new(),
                        refusals: Vec::new(),
                    },
                );
            } else if let Some(def) = definition(w, names, &f.text, n, result, fallible) {
                defs.insert(id, def);
            } else {
                let error = functions::definition_error(w, names, &f.text, n, false)
                    .unwrap_or_else(|| invalid(
                        n.span(),
                        "expected closed declarations or a field type projected from the subject",
                    ));
                errors.push((file, error));
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut batches = vec![];
    let mut claimed = FastMap::default();
    let mut inputs = functions::Inputs::default();
    for (&file, plan) in &files {
        let names = &plan.names;
        let f = w.file(file);
        let root = f.parsed.tree.root();
        let mut batch = Batch::default();
        let mut emit = |request: &written::Request| -> Result<(), Box<Diagnostic>> {
            let site = f.parsed.tree.node(request.site);
            let subject_id = request.subject;
            let subject = subject_id.map(|id| f.parsed.tree.node(w.item(id).node));
            let Some(id) = request.entry else {
                return if subject.is_none() {
                    Err(invalid(site.span(), "expected a visible declaring macro").into())
                } else {
                    Ok(())
                };
            };
            let Some(def) = defs.get(&id) else {
                return if subject.is_some() {
                    Ok(())
                } else {
                    Err(invalid(
                        site.span(),
                        "expected a macro that returns module declarations",
                    )
                    .into())
                };
            };
            let (arg, target, flag) = if let Input::Function(parameter) = def.input {
                let actual = parameter.argument(w, file, names, site, &mut inputs, &claimed)?;
                (actual.name, Some(actual.target), actual.flag)
            } else {
                let arg = def.argument(&f.text, site, subject).ok_or_else(|| {
                    let kind = match (def.input, subject.map(|s| s.kind())) {
                        (
                            Input::Subject {
                                kind: Some(K::StructItem),
                                ..
                            },
                            Some(K::EnumItem),
                        ) => Some("a struct"),
                        (
                            Input::Subject {
                                kind: Some(K::EnumItem),
                                ..
                            },
                            Some(K::StructItem),
                        ) => Some("an enum"),
                        _ => None,
                    };
                    if let Some(kind) = kind {
                        return Diagnostic::new(
                            codes::UNRESOLVED,
                            format!("{} applies to {kind}", w.item(id).name),
                            site.span(),
                            "this declaration has a different kind",
                        );
                    }
                    // A single subject parameter cannot receive a list
                    // of derives, even when no named options were passed.
                    if let Input::Subject { choices: false, .. } = def.input
                        && let Some(arg) = crate::macro_code::nested_derives(site, &f.text)
                    {
                        return Diagnostic::new(
                            codes::UNRESOLVED,
                            format!("{} takes no derives", w.item(id).name),
                            arg.span(),
                            "this macro has no `ConstArray<Trait>` parameter",
                        );
                    }
                    invalid(
                        site.span(),
                        "wrong subject or arguments for this declaration",
                    )
                })?;
                (arg, None, None)
            };
            let placement = Site {
                start: site.span().start,
                subject_id,
                arg: &arg,
                target,
                text: &f.text,
                uses: names,
                subject,
            };
            // Reporting an error precedes all placement, name claims and origins.
            for refusal in &def.refusals {
                refusal.check(flag, &placement, site, &w.item(id).name)?;
            }
            let results;
            let outputs = if let Some(kind) = evaluated.get(&id) {
                results = records::selected(
                    w,
                    evaluator.as_deref_mut().expect("evaluated entry"),
                    records::Invocation {
                        entry: id,
                        function: match (def.input, placement.target) {
                            (Input::Function(p), Some(t)) => Some(records::FunctionInput {
                                target: t.id,
                                parameter: p.position(p.function).unwrap(),
                                name: p.name.and_then(|n| p.position(n)),
                                flag: p.flag.and_then(|n| p.position(n)).zip(flag),
                            }),
                            _ => None,
                        },
                        subject: subject_id,
                        file,
                        bound: site.index(),
                        choices: matches!(def.input, Input::Subject { choices: true, .. }).then(
                            || {
                                crate::macro_code::nested_derives(site, &f.text).map_or(0, |arg| {
                                    arg.children().filter(|n| n.kind() == K::Bound).count() as u32
                                })
                            },
                        ),
                    },
                    &mut batch.bindings,
                    site,
                    names,
                    &files[&w.item(id).file].names,
                )?;
                if let ResultKind::One(expected) = kind
                    && (results.len() != 1 || results[0].decl.kind() != *expected)
                {
                    return Err(invalid(
                        site.span(),
                        if *expected == K::FnItem {
                            "expected exactly one generated function"
                        } else if *expected == K::EnumItem {
                            "expected exactly one generated enum"
                        } else {
                            "expected exactly one generated struct"
                        },
                    )
                    .into());
                }
                &results
            } else {
                &def.outputs
            };
            for header in outputs {
                let out = batch.tree.get_or_insert_with(|| Assembly::new(root));
                let start = f.text.len() as u32;
                let at = start + out.end().1;
                out.space("\n");
                let name = header.emit(out, &placement, None, &mut batch.bindings).ok_or_else(|| {
                    invalid(
                        site.span(),
                        "expected unique identifiers and field types independent of local parameters",
                    )
                })?;
                let ty = !matches!(header.decl.kind(), K::FnItem | K::ConstItem);
                let kind = match header.decl.kind() {
                    K::ImplItem => "implementation for",
                    K::FnItem => "function",
                    K::ConstItem => "constant",
                    _ => "type",
                };
                if header.receiver.is_none() {
                    let written = w.module(f.module).names.get(&name).and_then(|ids| {
                        ids.iter()
                            .copied()
                            .find(|&id| crate::resolve::type_namespace(w, Def::Item(id)) == ty)
                    });
                    let prior = written
                        .map(|id| (w.item(id).file, w.item(id).name_span))
                        .or_else(|| {
                            claimed.insert((f.module, ty, name.clone()), (file, site.span()))
                        });
                    if let Some(prior) = prior {
                        let d = Diagnostic::new(
                            codes::DECLARED_TWICE,
                            format!("`{name}` is already declared"),
                            site.span(),
                            format!("cannot generate another {kind} named `{name}`"),
                        );
                        return Err(show_prior(w, file, d, prior, "first declared here").into());
                    }
                }
                batch.origins.push(Origin {
                    generated: Span::new(at, start + out.end().1),
                    at: site.span(),
                    what: format!("the {kind} `{name}` declared by `{}`", w.item(id).name),
                });
            }
            Ok(())
        };
        for request in &plan.requests {
            if let Err(d) = emit(request) {
                return Err(vec![(file, *d)]);
            }
        }
        batches.push((file, batch));
    }
    Ok(Publication {
        batches,
        work: inputs.work,
    })
}
