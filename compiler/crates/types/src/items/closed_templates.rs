//! Closed templates are available before the first signature is collected.
//! Read their resolved syntax in the defining file, through Reader, so
//! replay records the declaration even when it has no runtime body.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Output {
    Type,
    BoolPat,
}

#[derive(Clone, Copy)]
pub(crate) enum BoolPattern {
    Wild,
    Literal(bool),
}

fn marker(reader: &Reader<'_>, file: FileId, t: Node<'_>) -> Option<Output> {
    if t.kind() != K::PathType || t.child(K::ValueArgs).is_some() {
        return None;
    }
    let Def::Item(id) = reader.def(file, last_segment(t)?.index())? else {
        return None;
    };
    if reader.std().lang_item("macros.type") == Some(id) && last_args(t).is_none() {
        return Some(Output::Type);
    }
    if reader.std().lang_item("macros.pat") != Some(id) {
        return None;
    }
    let mut args = last_args(t)?.children().filter(|n| !n.is_token());
    let arg = args.next()?;
    if args.next().is_some()
        || arg.kind() != K::PathType
        || last_args(arg).is_some()
        || arg.child(K::ValueArgs).is_some()
    {
        return None;
    }
    let Def::Builtin(i) = reader.def(file, last_segment(arg)?.index())? else {
        return None;
    };
    let (name, class, _) = BUILTIN[i as usize];
    (class == "prim" && name == "bool").then_some(Output::BoolPat)
}

fn entry(reader: &Reader<'_>, file: FileId, decl: Node<'_>) -> Option<Output> {
    if decl.kind() != K::MacroItem {
        return None;
    }
    marker(reader, file, decl.child(K::Ret)?.only_child()?)
}

fn as_pattern(p: Node<'_>) -> Option<BoolPattern> {
    match p.kind() {
        K::WildPat => Some(BoolPattern::Wild),
        K::LitPat => match p.only_child()?.kind() {
            K::True => Some(BoolPattern::Literal(true)),
            K::False => Some(BoolPattern::Literal(false)),
            _ => None,
        },
        _ => None,
    }
}

// This first tier has no inputs, generated names or observations of
// the calling scope. In particular it cannot call another declaring
// macro through its template, including under a tuple constructor.
pub(crate) fn closed(reader: &Reader<'_>, file: FileId, t: Node<'_>) -> bool {
    match t.kind() {
        K::TupleType => t
            .children()
            .filter(|c| !c.is_token())
            .all(|c| closed(reader, file, c)),
        K::PathType if t.child(K::ValueArgs).is_none() && last_args(t).is_none() => {
            matches!(last_segment(t).and_then(|x| reader.def(file,x.index())),
                     Some(Def::Builtin(i)) if BUILTIN[i as usize].1 == "prim")
        }
        _ => false,
    }
}

fn target<'r>(
    reader: &Reader<'r>,
    file: FileId,
    decl: Node<'r>,
    output: Output,
) -> Option<Node<'r>> {
    if decl.children().any(|n| {
        !n.is_token()
            && !matches!(
                n.kind(),
                K::Vis | K::MacroWord | K::Params | K::Ret | K::Block
            )
    }) || decl.child(K::Params)?.children().any(|p| !p.is_token())
    {
        return None;
    }
    let mut stmts = decl.child(K::Block)?.children().filter(|c| !c.is_token());
    let first = stmts.next()?;
    let tail = if first.kind() == K::LetStmt {
        stmts.next()?
    } else {
        first
    };
    if tail.kind() != K::ExprStmt || tail.child(K::Semi).is_some() || stmts.next().is_some() {
        return None;
    }
    let value = tail.only_child()?;
    let quote = if first.kind() == K::LetStmt {
        // The tail must return this binding, even if an item of the same
        // spelling exists. Do not discard an effect, contract or pattern.
        let mut nodes = first.children().filter(|n| !n.is_token());
        let pat = nodes.next()?;
        let binder = pat.only_child()?;
        let t = nodes.next()?;
        let literal = nodes.next()?;
        if nodes.next().is_some()
            || first.child(K::Mut).is_some()
            || pat.kind() != K::IdentPat
            || binder.kind() != K::Ident
            || marker(reader, file, t) != Some(output)
            || value.kind() != K::PathExpr
            || last_args(value).is_some()
            || !matches!(reader.def(file,last_segment(value)?.index()),
                    Some(Def::Local(l)) if l.decl == binder.index())
        {
            return None;
        }
        literal
    } else {
        value
    };
    if quote.kind() != K::TemplateExpr {
        return None;
    }
    let t = quote.children().find(|n| !n.is_token())?;
    match output {
        Output::Type => closed(reader, file, t).then_some(t),
        Output::BoolPat => as_pattern(t).map(|_| t),
    }
}

/// These closed templates need no expression job or runtime signature.
/// Validate even an unused definition, in both modes of collection.
pub(super) fn collect(reader: &Reader<'_>, sigs: &mut Sigs, file: FileId, decl: Node<'_>) -> bool {
    let Some(output) = entry(reader, file, decl) else {
        return false;
    };
    if target(reader, file, decl, output).is_none() {
        let annotation = match output {
            Output::Type => "Type",
            Output::BoolPat => "Pat<bool>",
        };
        if let Some(binding) = decl.child(K::Block).and_then(|b| b.child(K::LetStmt))
            && binding.child(K::Colon).is_none()
            && let Some(t) = binding.child(K::TemplateExpr)
            && let Some(name) = binding.child(K::IdentPat).and_then(|p| p.child(K::Ident))
        {
            let name = name.text(reader.text(file));
            sigs.diags.push((
                file,
                Diagnostic::new(
                    codes::MACRO_UNSUPPORTED,
                    format!("this template needs a type: write let {name}: {annotation}"),
                    t.span(),
                    "the annotation selects the template category",
                ),
            ));
            return true;
        }
        sigs.diags.push((
            file,
            Diagnostic::new(
                codes::MACRO_UNSUPPORTED,
                format!("expected a closed `{annotation}` template"),
                decl.span(),
                match output {
                    Output::Type => "quote a primitive type or tuple",
                    Output::BoolPat => "quote a boolean or `_`",
                },
            ),
        ));
    }
    true
}

fn definition<'r>(
    reader: &Reader<'r>,
    file: FileId,
    n: Node<'r>,
    output: Output,
) -> Option<(Node<'r>, FileId, Node<'r>)> {
    let call = n.child(K::BangExpr)?;
    let path = call.child(K::PathExpr)?;
    let Def::Item(id) = reader.def(file, last_segment(path)?.index())? else {
        return None;
    };
    let item = reader.item(id);
    if item.kind != ItemKind::Macro {
        return None;
    }
    let decl = reader.node(item.file, item.node);
    (entry(reader, item.file, decl)? == output).then_some((call, item.file, decl))
}

impl<'r> Reader<'r> {
    /// Checking, usefulness and export all need the same constructor.
    /// Resolve at the use and read the quoted pattern at its definition.
    pub(crate) fn bool_pattern(&self, file: FileId, n: Node<'r>) -> Option<BoolPattern> {
        let (call, origin, decl) = definition(self, file, n, Output::BoolPat)?;
        if call.children().filter(|n| !n.is_token()).count() != 1 {
            return None;
        }
        as_pattern(target(self, origin, decl, Output::BoolPat)?)
    }
}

impl<'r, S: Store> Lower<'_, 'r, S> {
    pub(super) fn place_type(&mut self, n: Node<'r>) -> Ty {
        if let Some(binder) = declaring::field_binder(self.reader, self.file, n)
            && let Some(position) = self.generics.iter().position(|g| g.decl == binder)
        {
            return self.mk(Kind::Param(position as u32));
        }
        let Some((call, file, decl)) = definition(self.reader, self.file, n, Output::Type) else {
            return self.error(Diagnostic::new(
                codes::MACRO_UNSUPPORTED,
                "expected a type macro",
                n.span(),
                "only a macro returning `Type` can be used here",
            ));
        };
        if call.children().filter(|x| !x.is_token()).count() != 1 {
            return self.error(Diagnostic::new(
                codes::WRONG_COUNT,
                "this type macro takes no arguments",
                call.span(),
                "remove these arguments",
            ));
        }
        let Some(t) = target(self.reader, file, decl, Output::Type) else {
            // The error belongs to the declaration, once.
            return self.mk(Kind::Error);
        };
        self.in_definition(file, t, &[], None)
    }
}
