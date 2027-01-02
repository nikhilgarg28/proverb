//! Check a declaration result against resolved standard constructors. Only
//! a named fragment can cross `Ok`. Record early exits in program order so
//! that no failed invocation allocates an output or reserves its name.
use super::*;

/// Classify the success type first, so a malformed error type cannot
/// hide an unused declaration. Expression macros have a separate checker.
pub(super) fn result(w: &World, uses: &Uses, ret: Node<'_>) -> Option<(ResultKind, bool)> {
    let id = item(uses, ret)?;
    if let Some(kind) = result_kind(w, id) {
        return Some((kind, false));
    }
    if !w.is_lang(id, "result") {
        return None;
    }
    let code = segment(ret)?
        .child(K::GenericArgs)?
        .children()
        .find(|n| !n.is_token())?;
    Some((result_kind(w, item(uses, code)?)?, true))
}

pub(super) fn valid(w: &World, uses: &Uses, ret: Node<'_>) -> Option<()> {
    let (code, error) = operands(segment(ret)?.child(K::GenericArgs)?)?;
    if ![code, error].into_iter().all(|n| {
        n.kind() == K::PathType
            && !n
                .subtree()
                .any(|c| matches!(c.kind(), K::GenericArgs | K::ValueArgs))
    }) || !w.is_lang(item(uses, error)?, "macros.error")
    {
        return None;
    }
    Some(())
}

pub(super) fn boolean(node: Node<'_>) -> Option<bool> {
    if node.kind() != K::Lit {
        return None;
    }
    match node.only_child()?.kind() {
        K::True => Some(true),
        K::False => Some(false),
        _ => None,
    }
}

pub(super) enum Outcome<'a> {
    Success(Node<'a>),
    Error(Node<'a>),
}

/// Match the standard Result constructor, including through aliases.
pub(super) fn constructor<'a>(w: &World, uses: &Uses, call: Node<'a>) -> Option<Outcome<'a>> {
    let (path, args) = operands(call)?;
    if call.kind() != K::CallExpr
        || path.kind() != K::PathExpr
        || args.kind() != K::Args
        || path
            .subtree()
            .any(|c| matches!(c.kind(), K::GenericArgs | K::ValueArgs))
    {
        return None;
    }
    let Def::Variant(id, i) = binding(uses, path)? else {
        return None;
    };
    if !w.is_lang(id, "result") {
        return None;
    }
    let value = one(args)?;
    match w.item(id).variants.get(i as usize)?.0.as_str() {
        "Ok" => Some(Outcome::Success(value)),
        "Err" => Some(Outcome::Error(value)),
        _ => None,
    }
}

pub(super) struct Refusal {
    // None denotes an unconditional error. Otherwise test the argument
    // against the indicated value.
    when: Option<bool>,
    position: usize,
    message: Vec<Part>,
}

fn parameter(uses: &Uses, path: Node<'_>) -> Option<u32> {
    if path.kind() != K::PathExpr || path.only_child()?.only_child()?.kind() != K::Ident {
        return None;
    }
    let Def::Local(local) = binding(uses, path)? else {
        return None;
    };
    (local.kind == LocalKind::Param).then_some(local.decl)
}

impl Refusal {
    pub(super) fn read(
        w: &World,
        uses: &Uses,
        input: Input,
        text: &str,
        error: Node<'_>,
        condition: Option<Node<'_>>,
    ) -> Option<Self> {
        let Input::Function(p) = input else {
            return None;
        };
        let when = if let Some(c) = condition {
            let negated = c.kind() == K::PrefixExpr && c.child(K::Bang).is_some();
            let test = if negated { one(c)? } else { c };
            if parameter(uses, test)? != p.flag? {
                return None;
            }
            Some(!negated)
        } else {
            None
        };
        let (path, args) = operands(error)?;
        let (owner, method) = operands(path)?;
        if error.kind() != K::CallExpr
            || path.kind() != K::PathExpr
            || args.kind() != K::Args
            || owner.kind() != K::PathSeg
            || method.kind() != K::PathSeg
            || method.only_child()?.text(text) != "at"
            || !matches!(uses.def(owner.only_child()?.index()), Some(Def::Item(id)) if w.is_lang(id,"macros.error"))
            || !matches!(binding(uses, path), Some(Def::Member))
        {
            return None;
        }
        let (source, message) = operands(args)?;
        Some(Self {
            when,
            position: p.position(parameter(uses, source)?)?,
            message: spelling(w, uses, input, None, text, message)?,
        })
    }

    pub(super) fn check(
        &self,
        flag: Option<bool>,
        placement: &Site<'_>,
        site: Node<'_>,
        generator: &str,
    ) -> Result<(), Box<Diagnostic>> {
        if self.when.is_some() && flag != self.when {
            return Ok(());
        }
        let at = site
            .child(K::BangExpr)
            .and_then(|call| {
                call.children()
                    .filter(|n| !n.is_token())
                    .nth(self.position + 1)
            })
            .map_or(site.span(), |arg| arg.span());
        let message = render(&self.message, placement, None)
            .ok_or_else(|| invalid(at, "expected a message about a macro input"))?;
        Err(Diagnostic::new(
            codes::UNRESOLVED,
            message,
            at,
            format!("rejected by `{generator}`"),
        )
        .also(site.span(), "the macro was invoked here")
        .into())
    }
}
