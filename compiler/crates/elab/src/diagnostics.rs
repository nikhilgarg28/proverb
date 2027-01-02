//! Map failed source obligations back to the syntax that introduced them.
//! The driver and corpus tools supply their own source files and rendering.
use crate::from_typed::{FnOrigins, SourceError, SourceMessage};
use proverb_core::chapter13::error::{Cause, CoreError, Rule, Unfound, UnrollHint, Why};
use proverb_syntax::{Code, Diagnostic, Kind, Node, SourceText, Span, Tree};
use proverb_typed::Mode;

/// An error that may have no source site, e.g. a missing declaration.
pub struct Failure {
    pub code: u16,
    pub message: String,
    pub help: String,
    /// What the compiler found out on the way, such as why a search for
    /// a proof stopped.
    pub notes: Vec<String>,
}

impl Failure {
    pub fn new(code: u16, message: impl Into<String>, help: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            help: help.into(),
            notes: Vec::new(),
        }
    }

    pub fn at(self, at: Node<'_>, text: &str) -> Diagnostic {
        let mut failure = self;
        // A move in a shared arm can be located at the enclosing match.
        if failure.code == 310
            && let Some(name) = std::iter::successors(Some(at), |n| n.parent())
                .filter(|n| n.kind() == Kind::MatchExpr)
                .find_map(|n| {
                    let scrut = n.children().find(|c| !c.is_token())?;
                    let name = single_name(scrut, text)?;
                    (n.index() == at.index() || single_name(at, text) == Some(name)).then_some(name)
                })
        {
            failure.help = format!(
                "Use `match &{name}` to inspect the value and keep it available in the arm."
            );
        }
        let message = match (failure.code, at.kind()) {
            (312, proverb_syntax::Kind::ProveExpr) => at
                .child(proverb_syntax::Kind::ParenExpr)
                .map(|goal| format!("cannot prove `{}`", goal.text(text)))
                .unwrap_or(failure.message),
            (312, proverb_syntax::Kind::CallExpr | proverb_syntax::Kind::MethodCall) => {
                "cannot prove the condition required by this call".to_string()
            }
            _ => failure.message,
        };
        Self { message, ..failure }.render(at)
    }

    fn render(self, at: Node<'_>) -> Diagnostic {
        let failure = self;
        let mut d = Diagnostic::new(Code(failure.code), failure.message, at.span(), "here");
        for note in failure.notes {
            d = d.note(note);
        }
        d.help(failure.help)
    }
}

/// Where an error at `at` is shown: a declaration's attributes are not a part
/// of what is wrong with it.
fn place(at: Node<'_>) -> Span {
    let span = at.span();
    let mut parts = at.children().skip_while(|n| n.kind() == Kind::Attr);
    match (at.child(Kind::Attr), parts.next()) {
        (Some(_), Some(first)) => Span::new(first.span().start, span.end),
        _ => span,
    }
}

fn source_error(error: &SourceError, at: Node<'_>, tree: &Tree, text: &SourceText) -> Diagnostic {
    if let SourceMessage::Unfound(e) = &error.message {
        return unfound(e, at);
    }
    // a decider that a declaration asks for is asked for by its attribute
    let asks = (error.code == crate::codes::NO_DECIDER.0).then(|| proverb_syntax::decidable(at));
    let mut span = match asks.flatten() {
        Some(attribute) => attribute.span(),
        None => place(at),
    };
    let mut used = None;
    if let SourceMessage::NoHeldAtExit(by) = error.message {
        used = by;
        // a block that just ends is left at its closing brace
        if at.kind() == Kind::Block {
            span = Span::new(span.end - 1, span.end);
        }
    }
    let mut d = Diagnostic::new(Code(error.code), error.message.render(), span, "here");
    if let Some(by) = used {
        d = d.also(tree.node(by.0).span(), "this used the permission up");
    }
    if let SourceMessage::MissingEntry { ty, mode, indexed } = &error.message
        && in_closure(text, at)
    {
        let mode = match mode {
            Mode::Val => "",
            Mode::Shr => "&",
            Mode::Mut => "&mut ",
        };
        // The message writes a key by the name of what holds it, which the
        // closure can't write.
        let (ty, arguments, key) = match indexed {
            true => (
                ty.split_once('<').map_or(&**ty, |(head, _)| head),
                "<..>",
                " `using<k>` gives a block's key a name.",
            ),
            false => (&**ty, "", ""),
        };
        return d.help(format!(
            "A closure uses only what it lists. Write `needs({mode}{ty}{arguments})` after its parameters, and braces around its body.{key}"
        ));
    }
    if let SourceMessage::Unroll(hint) = &error.message {
        return d.help(unroll_help(at, text, hint, None, false));
    }
    d.help(error.help.clone())
}

/// Check the scopes enclosing the edit, including the bindings of a
/// preceding let, but not a later binding or one in a sibling block.
fn shadows_unroll(at: Node<'_>, text: &str) -> bool {
    let named = |item: Node<'_>| {
        item.child(Kind::Ident)
            .is_some_and(|n| n.text(text) == "unroll")
    };
    let declares = |item: Node<'_>| {
        named(item)
            || (item.kind() == Kind::UseItem
                && item
                    .subtree()
                    .any(|n| n.kind() == Kind::Ident && n.text(text) == "unroll"))
    };
    // Resolution gives an inline module its own file and item list.
    if at.file().children().any(declares) {
        return true;
    }
    let binds = |pat: Node<'_>| {
        pat.subtree()
            .any(|n| n.kind() == Kind::IdentPat && named(n))
    };
    let let_binds = |binding: Node<'_>| {
        binding
            .children()
            .take_while(|n| n.kind() != Kind::Eq)
            .any(binds)
    };
    for scope in std::iter::successors(at.parent(), |n| n.parent()) {
        // A successful let link binds its pattern in later links and
        // the body, but not in its own initializer, loop gives or else.
        if let Some((condition, body, _)) = scope.conditional_parts()
            && (at.index() < condition.end_index()
                || (body.index()..body.end_index()).contains(&at.index()))
        {
            let mut links = vec![condition];
            while let Some(link) = links.pop() {
                match link.kind() {
                    Kind::BinExpr => links.extend(link.children().filter(|n| !n.is_token())),
                    Kind::LetExpr if link.end_index() <= at.index() && let_binds(link) => {
                        return true;
                    }
                    _ => {}
                }
            }
        }
        for child in scope.children() {
            let shadow = match child.kind() {
                Kind::Params | Kind::Needs | Kind::Generics => {
                    child.children().any(|n| named(n) || binds(n))
                }
                Kind::LetStmt if child.end_index() <= at.index() => let_binds(child),
                Kind::FnItem | Kind::UseItem if scope.kind() == Kind::Block => declares(child),
                _ if matches!(scope.kind(), Kind::MatchArm | Kind::ForExpr)
                    && child.end_index() <= at.index() =>
                {
                    binds(child)
                }
                _ => false,
            };
            if shadow {
                return true;
            }
        }
    }
    false
}

/// Runtime entries move to ordinary parameters or results in Core.
/// Count from the last proof so proof parameters before `needs` don't
/// contribute to its length. Recover the positions of the other entries
/// from the source signature, only on a diagnostic.
fn proof_position(contract: Node<'_>, after: usize) -> Option<(usize, usize)> {
    let entries = contract
        .children()
        .filter(|n| n.kind() == Kind::ContractItem)
        .collect::<Vec<_>>();
    let (pos, _) = entries
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, n)| n.proof_annotation().is_some())
        .nth(after)?;
    Some((pos, entries.len() - pos - 1))
}

fn unroll_help(
    at: Node<'_>,
    text: &str,
    hint: &UnrollHint,
    contract: Option<Node<'_>>,
    guarantee: bool,
) -> String {
    let shadowed = shadows_unroll(at, text);
    let name = if shadowed {
        "std::proof::unroll"
    } else {
        "unroll"
    };
    let proof = format!("prove!(_) by {name}");
    let range = &hint.range;
    let entries = || {
        let (before, after) = contract
            .and_then(|n| proof_position(n, hint.after))
            .unwrap_or((hint.before, hint.after));
        format!("# ({}{proof}{})", "_, ".repeat(before), ", _".repeat(after))
    };
    if guarantee {
        // Group the whole result so # cannot attach to a call or to
        // the last operand of an expression.
        let entries = entries();
        if matches!(
            at.kind(),
            Kind::CallExpr
                | Kind::MethodCall
                | Kind::DerefExpr
                | Kind::BinExpr
                | Kind::PrefixExpr
                | Kind::CastExpr
                | Kind::RefExpr
                | Kind::ChainExpr
                | Kind::RangeExpr
        ) {
            let value = at.text(text);
            return format!(
                "To prove the guarantee for each number in `{range}`, return `({value}) {entries}`."
            );
        }
        return format!(
            "To prove the guarantee for each number in `{range}`, write `{entries}` after the returned value."
        );
    }
    let suggestion = match at.kind() {
        Kind::CallExpr | Kind::MethodCall => format!("{} {}", at.text(text), entries()),
        _ => proof,
    };
    format!("To prove the goal for each number in `{range}`, write `{suggestion}`.")
}

/// Whether `at` is in the body of a closure. Its function is in an
/// implementation for a type that the compiler made up for the closure.
fn in_closure(text: &SourceText, at: Node<'_>) -> bool {
    let mut around = std::iter::successors(Some(at), |n| n.parent());
    let function = around.find(|n| n.kind() == Kind::FnItem);
    let item = around.find(|n| n.kind() == Kind::ImplItem);
    let (Some(_), Some(item)) = (function, item) else {
        return false;
    };
    let types = item.children().filter(|n| n.kind() == Kind::PathType);
    let name = types
        .last()
        .and_then(|ty| ty.subtree().find(|n| n.kind() == Kind::Ident));
    name.is_some_and(|name| text.invented(name.text(text)).is_some())
}

/// A strategy that found no proof, at the strategy.
fn unfound(e: &Unfound, at: Node<'_>) -> Diagnostic {
    let d = Diagnostic::new(Code(e.code), e.message.clone(), at.span(), e.label.clone());
    let d = e.notes.iter().fold(d, |d, n| d.note(n.clone()));
    d.help(e.help.clone())
}

pub fn elaboration(
    stop: &crate::from_source::Stop,
    resolved: &proverb_resolve::Resolved,
) -> Result<(u32, Diagnostic), Failure> {
    if let Some((error, node)) = &stop.diagnostic
        && let Some(f) = resolved.world.files.get(error.file as usize)
    {
        let tree = &f.parsed.tree;
        if error.code == 312
            && let Some((site, field)) = f.zero_proof(tree.node(node.0).span().start, |n| matches!(resolved.files[error.file as usize].uses.def(n), Some(proverb_resolve::Def::Item(id)) if resolved.world.is_lang(id, "bytes.zero")))
        {
            let d = Diagnostic::new(
                proverb_types::codes::BYTE_DERIVE,
                format!("cannot prove `{field}` for the zero value"),
                site,
                format!("the proof of `{field}` does not follow for these zero fields"),
            ).help("construct the value with an explicit proof, or remove the Zeroable derive");
            return Ok((error.file, d));
        }
        return Ok((
            error.file,
            source_error(error, tree.node(node.0), tree, &f.text),
        ));
    }
    let failure = if stop.internal {
        Failure::new(
            crate::codes::COMPILER_BUG.0,
            format!("the compiler broke one of its own rules: {}", stop.why),
            crate::codes::COMPILER_BUG_HELP,
        )
    } else {
        Failure::new(
            crate::codes::NOT_YET.0,
            stop.why.clone(),
            crate::codes::NOT_YET_HELP,
        )
    };
    match stop.at {
        Some((file, node)) if let Some(f) = resolved.world.files.get(file as usize) => {
            let at = f.parsed.tree.node(node.0);
            let label = if stop.internal {
                "while compiling this"
            } else {
                "not supported yet"
            };
            let d = Diagnostic::new(Code(failure.code), failure.message, at.span(), label)
                .help(failure.help);
            Ok((file, d))
        }
        _ => Err(failure),
    }
}

/// The proof written for a range does not prove its bounds.
fn range_proof() -> Failure {
    Failure::new(
        312,
        "this term does not prove the range is in bounds",
        "For `xs[a..b]`, prove `a <= b && b <= xs.len()`. For `xs[a..=b]`, prove `a <= b + 1 && b < xs.len()`.",
    )
}

pub fn rejection<'a>(
    e: &CoreError,
    origins: &[FnOrigins],
    lookup: impl Fn(u32) -> Option<&'a proverb_resolve::File>,
) -> Result<(u32, Diagnostic), Failure> {
    let file = |i| lookup(i).map(|f| (&f.parsed.tree, &f.text));
    let mut failure = chapter13_failure(e);
    match e.why.as_deref() {
        Some(Why::Note(why)) => failure.notes.push(why.to_string()),
        Some(Why::Broken(what)) => {
            failure = Failure::new(
                crate::codes::COMPILER_BUG.0,
                format!("the compiler broke one of its own rules: {what}"),
                crate::codes::COMPILER_BUG_HELP,
            );
        }
        Some(Why::Unroll(_) | Why::Strategy(_)) | None => {}
    }
    let decl = match &e.cause {
        Some(Cause::ErasedCycle(caller)) => caller,
        _ => &e.decl,
    };
    let Some(f) = origins.iter().find(|f| !decl.is_empty() && f.name == *decl) else {
        for f in origins {
            if let Some(contract) = &f.contract
                && contract.name == *decl
                && let Some((tree, text)) = file(f.file)
            {
                let give = match (&e.cause, e.path.as_slice()) {
                    (Some(Cause::TraitGuarantee(i)), _) => Some(*i),
                    (Some(Cause::BindingType | Cause::JoinProof), [n]) => {
                        contract.statements.get(*n as usize).copied().flatten()
                    }
                    _ => None,
                };
                if let Some(node) = give.and_then(|i| contract.gives.get(i)) {
                    failure.message = "the guarantee does not match the trait declaration".into();
                    failure.help = "State the trait's guarantee or unfold the implementation's own logic member once.".into();
                    return Ok((f.file, failure.at(tree.node(node.0), text)));
                }
                return Ok((f.file, failure.at(tree.node(f.decl.0), text)));
            }
        }
        return Err(failure);
    };
    if let Some(Cause::NestedBinding(term)) = &e.cause
        && let Some((error, node)) = f.failed_annotation(term)
        && let Some((tree, text)) = file(error.file)
    {
        return Ok((
            error.file,
            source_error(&error, tree.node(node.0), tree, text),
        ));
    }
    if let Some(Cause::LogicalBinding(index)) = &e.cause
        && let Some(at) = f.logical_bindings.get(*index)
        && let Some((tree, text)) = file(f.file)
    {
        let node = tree.node(at.0);
        let d = match f.stated_proof(*at) {
            Some(error) => source_error(&error, node, tree, text),
            None => failure.at(node, text),
        };
        return Ok((f.file, d));
    }
    if e.rule == Rule::SyntaxDecls
        && let Some((error, node)) = f.rejected_proof()
        && let Some((tree, text)) = file(error.file)
    {
        return Ok((
            error.file,
            source_error(&error, tree.node(node.0), tree, text),
        ));
    }
    let Some((tree, text)) = file(f.file) else {
        return Err(failure);
    };
    if let Some(Why::Strategy(e)) = e.why.as_deref() {
        let node = f.origins.strategies.get(&e.hole).unwrap_or(&f.decl);
        return Ok((f.file, unfound(e, tree.node(node.0))));
    }
    if failure.code == crate::codes::PROOF_NOT_FOUND.0 && in_closure(text, tree.node(f.decl.0)) {
        let note = "a closure knows only the facts that it lists, as `[@(..)] |x| ..`";
        failure.notes.push(note.into());
    }
    // A range's bounds are a fact stated before the range itself, so its
    // proof is a hole of that fact, or is refused as that fact's.
    if let Some(Cause::MissingBounds(id) | Cause::Hole(id)) = &e.cause
        && let Some(node) = f.origins.bounds.get(id)
    {
        let at = tree.node(node.0);
        let access = at.text(text);
        let mut d = Diagnostic::new(
            crate::codes::PROOF_NOT_FOUND,
            format!("cannot prove that `{access}` is in bounds"),
            at.span(),
            "a bounds proof is needed here",
        );
        for note in failure.notes {
            d = d.note(note);
        }
        let d = d.help(failure.help);
        return Ok((f.file, d));
    }
    if matches!(e.cause, Some(Cause::BindingType))
        && let Some(range) = f.origins.node_at(&e.path)
        && f.origins.ranges.contains(&range)
    {
        return Ok((f.file, range_proof().at(tree.node(range.0), text)));
    }
    let guarantee = match &e.cause {
        Some(Cause::ReturnGuarantee) => true,
        Some(Cause::Hole(id)) => f.origins.guarantees.contains(id),
        _ => false,
    };
    let node = f.origins.node_at(&e.path).unwrap_or(f.decl);
    let at = tree.node(node.0);
    // A source move may lower to a read and a clear when Some hides
    // Copy. Core correctly rejects the next read but only knows the
    // representation, so recover the move diagnostic at that use.
    if matches!(e.cause, Some(Cause::UnavailableCopy))
        && let Some(use_) = f
            .origins
            .moved_reads
            .iter()
            .find(|n| (at.index()..at.end_index()).contains(&n.0))
    {
        return Ok((f.file, used_moved().at(tree.node(use_.0), text)));
    }
    // The call producing the returned value may have no preconditions.
    // The obligation here belongs to the enclosing function.
    if guarantee {
        if let Some((site, name)) =
            lookup(f.file).and_then(|source| source.field_test(tree.node(f.decl.0).span().start))
        {
            let d = Diagnostic::new(
                proverb_types::codes::BYTE_DERIVE,
                format!("cannot prove that the test decides `{name}`"),
                site,
                format!(
                    "cannot rule out that `{name}` can hold where this is false, or the reverse"
                ),
            )
            .help("make the test true exactly when the proposition holds");
            return Ok((f.file, d));
        }
        failure.message = GUARANTEE.into();
        let gives = tree.node(f.decl.0).child(Kind::Gives);
        failure.help = match e.why.as_deref() {
            Some(Why::Unroll(hint)) => unroll_help(at, text, hint, gives, true),
            _ => GUARANTEE_HELP.into(),
        };
        if let Some(gives) = gives {
            failure
                .notes
                .insert(0, format!("the function promises `{}`", gives.text(text)));
        }
        // An empty block only returns. Otherwise the body as a whole
        // establishes the final state, including writes before the exit.
        let site = if at.kind() == Kind::Block && at.children().all(|n| n.is_token()) {
            at.child(Kind::RBrace).unwrap_or(at)
        } else {
            at
        };
        return Ok((f.file, failure.render(site)));
    }
    // Other absurd statements can be generated, for example at the exit
    // of a loop without breaks. Only blame a written empty proof match.
    if e.rule == Rule::CheckAbsurd
        && at.kind() == proverb_syntax::Kind::MatchExpr
        && at.child(proverb_syntax::Kind::MatchArm).is_none()
    {
        failure = Failure::new(
            proverb_types::codes::MISMATCH.0,
            "a match with no arms on a proof requires a proof of `False`",
            "Match the proof of `False` itself, or give an arm for each way the proposition is proved.",
        );
    }
    if failure.code == proverb_types::codes::MISMATCH.0
        && let Some(d) = stale_proof(tree, text, at)
    {
        return Ok((f.file, d));
    }
    if let Some(Why::Unroll(hint)) = e.why.as_deref() {
        let needs = hint.callee.as_ref().and_then(|name| {
            let callee = origins.iter().find(|origin| origin.name == *name)?;
            let (source, _) = file(callee.file)?;
            source.node(callee.decl.0).child(Kind::Needs)
        });
        failure.help = unroll_help(at, text, hint, needs, false);
    }
    Ok((f.file, failure.at(at, text)))
}

/// The name that a path or a pattern consists of.
fn single_name<'a>(n: Node<'a>, text: &'a str) -> Option<&'a str> {
    let nodes = n.end_index() - n.index();
    let names = n.subtree().filter(|c| c.kind() == Kind::Ident);
    (nodes <= 3 && names.count() == 1).then(|| n.text(text))
}

/// Why a term was refused in `at`, where a proof that it names was written
/// about a variable's older value. Core has already refused the term, so the
/// names are compared as they are written.
fn stale_proof(tree: &Tree, text: &str, at: Node<'_>) -> Option<Diagnostic> {
    let name = |n| single_name(n, text);
    let mut around = std::iter::successors(Some(at), |n| n.parent());
    let owner = around.find(|n| n.kind() == Kind::FnItem)?;
    let before = |i: u32| (owner.index()..i).rev().map(|i| tree.node(i));
    for used in at.subtree().filter(|n| n.kind() == Kind::PathExpr) {
        let Some(proof) = name(used) else {
            continue;
        };
        let declares = |n: &Node<'_>| {
            let mut names = n.subtree().filter(|c| c.kind() == Kind::Ident);
            names.next().is_some_and(|c| c.text(text) == proof)
        };
        let declared = before(at.index())
            .filter(|n| n.proof_annotation().is_some())
            .find(declares);
        let Some(declared) = declared else {
            continue;
        };
        let about = declared.proof_annotation()?;
        for local in about
            .subtree()
            .filter_map(|n| (n.kind() == Kind::PathExpr).then(|| name(n))?)
        {
            let since = declared.end_index()..at.index();
            // a new variable of the same name is not a change
            let again = since.clone().map(|i| tree.node(i));
            let binds = |n: Node<'_>| {
                let bound = n.child(Kind::Ident);
                n.kind() == Kind::IdentPat && bound.is_some_and(|c| c.text(text) == local)
            };
            if again.clone().any(binds) {
                continue;
            }
            let mut changes = again.filter(|n| match n.kind() {
                Kind::AssignExpr => true,
                Kind::RefExpr => n.child(Kind::Mut).is_some(),
                _ => false,
            });
            let change = changes.find(|n| {
                let place = n.children().find(|c| !c.is_token());
                let mut names = place.into_iter().flat_map(Node::subtree);
                names
                    .find(|c| c.kind() == Kind::Ident)
                    .is_some_and(|c| c.text(text) == local)
            });
            if let Some(change) = change {
                let message = format!("`{local}` has changed since `{proof}` was proved");
                let code = proverb_types::codes::MISMATCH;
                let label = "this is about the older value";
                let help = format!(
                    "Prove the fact again after the change, with `let {proof}: {} = _;`.",
                    about.text(text)
                );
                let d = Diagnostic::new(code, message, used.span(), label);
                return Some(d.also(change.span(), "it changes here").help(help));
            }
        }
    }
    None
}

/// Source diagnostics for failed premises of the checked program. A
/// different premise of the same rule can still be a compiler error.
/// A proof a path carries to a join or a return that does not prove what
/// is due there.
const JOIN_PROOF: &str = "the proof carried by this path no longer establishes the required fact";
const JOIN_PROOF_HELP: &str =
    "After changing a value, update the proof about it on every path before continuing.";
/// A return where the function's `gives` do not follow.
const GUARANTEE: &str = "cannot prove the function's guarantee at this return";
const GUARANTEE_HELP: &str =
    "Prove the guarantee before returning or supply its proof at the return.";

fn used_moved() -> Failure {
    Failure::new(
        310,
        "this value is no longer available on every path",
        "Use the value before moving it, borrow it instead, or replace it before this use.",
    )
}

fn chapter13_failure(e: &proverb_core::chapter13::error::CoreError) -> Failure {
    match e.cause.clone() {
        // Elements are not given values one at a time (`values.element.move`).
        Some(Cause::UnavailableCopy) if e.rule == Rule::CheckElement => Failure::new(
            303,
            "this array is used before it is assigned on every path",
            "Give the whole array a value first, such as `[0; 4]`. Its elements cannot be assigned one by one before that.",
        ),
        Some(Cause::UnavailableMove) if e.rule == Rule::CheckElement => Failure::new(
            310,
            "this array has no value on some path that reaches this use",
            "It was moved, or was never assigned. Give the whole array a value before using an element of it.",
        ),
        Some(Cause::UnavailableCopy) => Failure::new(
            303,
            "this value is read before it is assigned on every path",
            "Give it a value on every path that reaches this read.",
        ),
        Some(Cause::UnavailableMove) => used_moved(),
        Some(Cause::PartlyMoved) => Failure::new(
            304,
            "this value is missing a field that was moved out",
            "Replace the missing field before using the whole value, or use the remaining fields separately.",
        ),
        Some(Cause::InconsistentMove) => Failure::new(
            305,
            "the paths reaching this point disagree about which values have been moved",
            "Move the same values on every path, or replace them before the paths meet.",
        ),
        Some(Cause::IncompleteReturn) => Failure::new(
            306,
            "a mutable argument is missing a value when this function returns",
            "Replace the moved value on every path before returning to the caller.",
        ),
        Some(Cause::LentExclusively) => Failure::new(
            307,
            "conflicting borrows: this reads a place that is lent exclusively",
            "Read it into a local first, or end the exclusive borrow before this.",
        ),
        Some(Cause::MoveFromShared) => Failure::new(
            crate::codes::MOVED_FROM_SHARED.0,
            "a value cannot be moved through a shared borrow",
            "Borrow the value, or pass it by value if the caller can give it up.",
        ),
        Some(Cause::AliasIncomplete) => Failure::new(
            309,
            "the borrowed place is missing a value when the alias ends",
            "Replace the moved value before leaving this block, including on early exits.",
        ),
        Some(Cause::NoDrop) => Failure::new(
            311,
            "this value cannot be discarded",
            "Consume or return the value on every path.",
        ),
        Some(Cause::LocalRoot) => Failure::new(
            315,
            "the returned place is local to this function",
            "Return a place rooted in a borrowed parameter that outlives the call.",
        ),
        Some(Cause::DependentField) => Failure::new(
            313,
            "another field depends on the field returned for exclusive access",
            "Return shared access, or update the dependent fields together.",
        ),
        Some(Cause::DependentPart) => Failure::new(
            313,
            "another field depends on the field borrowed for exclusive access",
            "Borrow the whole value, or update the dependent fields together.",
        ),
        Some(Cause::SealedOpen) => Failure::new(
            313,
            "a private field of this value depends on the field assigned",
            "Change it through the functions of the module that declares its type.",
        ),
        Some(Cause::OverlappingResults) => Failure::new(
            307,
            "an exclusive result overlaps another returned place",
            "Return disjoint places or use shared access for both results.",
        ),
        Some(Cause::HeldPayload) => Failure::new(
            307,
            "a borrow of the enclosed value outlives its owner",
            "Borrow the package from the caller or return an owned value.",
        ),
        Some(Cause::HeldResult) => Failure::new(
            307,
            "a returned place overlaps one that is still borrowed",
            "Return the place through the alias or the call that borrows it, or return a place apart from it.",
        ),
        Some(Cause::ArithmeticProof {
            op,
            width,
            signed,
            size,
        }) => {
            let Some(requirement) =
                crate::from_typed::arithmetic_requirement(op, signed, (!size).then_some(width))
            else {
                return compiler_bug(e);
            };
            Failure::new(
                312,
                if e.rule == Rule::ElabHole {
                    format!("cannot prove `{requirement}`")
                } else {
                    format!("this term does not prove `{requirement}`")
                },
                "Here `a` and `b` are the left and right operands. Pass a proof of this proposition with `by`.",
            )
        }
        Some(Cause::MissingBounds(_)) => Failure::new(
            312,
            "a bounds proof is missing in this function",
            "Establish the bounds before this point or supply their proof with `by`.",
        ),
        Some(Cause::ReturnGuarantee) => Failure::new(312, GUARANTEE, GUARANTEE_HELP),
        Some(Cause::JoinProof) => Failure::new(312, JOIN_PROOF, JOIN_PROOF_HELP),
        Some(Cause::IndexProof) => Failure::new(
            312,
            "this term does not prove the index is in bounds",
            "For `xs[i]`, pass a proof of `i < xs.len()` at this access.",
        ),
        Some(Cause::RangeProof) => range_proof(),
        Some(Cause::FieldIndex(info)) => {
            let proverb_core::chapter13::error::FieldIndex {
                field,
                permission,
                index,
            } = *info;
            let part = match (permission.as_str(), index) {
                // `Share<C, at, stake>`: its type argument, then its indices
                ("Share", 1) => "asset".to_owned(),
                ("Share", 2) => "stake".to_owned(),
                _ => format!("index {}", index + 1),
            };
            Failure::new(
                312,
                format!("the {part} of `{field}` does not match the record"),
                "Supply a permission indexed by the values stored in this record.",
            )
        }
        Some(Cause::ErasedCycle(_)) => Failure::new(
            200,
            "this helper can reach a cycle of permission calls",
            "Break the cycle. For a trait call, check both the default body and its overrides.",
        ),
        Some(Cause::RecordIndices) => Failure::new(
            200,
            "the logical indices of this record do not match the required type",
            "Check the index arguments on the record, the binding and the function signature.",
        ),
        Some(Cause::BranchProofs) => Failure::new(
            201,
            "the branches do not give the same proofs, so a `let` cannot name them",
            "Name what a branch proves in a `let` inside the branch.",
        ),
        Some(Cause::PointerProofs) => Failure::new(
            200,
            "the pointer's type does not state the same proofs as the function's",
            "Write the propositions in the `needs` and `gives` of the pointer type as the function has them.",
        ),
        Some(Cause::PermissionType) => Failure::new(
            200,
            "the permission does not have the required type",
            "Check that the permission and all its indices match the required permission.",
        ),
        Some(Cause::NestedBinding(_)) => compiler_bug(e),
        Some(Cause::Hole(_)) => Failure::new(
            312,
            "no fact in scope proves what this needs",
            "Establish the fact before this point with `needs` or an `assert`, or pass its proof.",
        ),
        Some(Cause::BindingType) if e.rule == Rule::CheckPack => Failure::new(
            200,
            "a logical field no longer matches the other fields of this struct",
            "When a field changes, replace any proof about its old value with a proof about its new value on every affected path.",
        ),
        Some(Cause::BindingType | Cause::LogicalBinding(_)) => Failure::new(
            200,
            "the term does not have the expected logical type",
            "Check the proposition and its arguments. A callee's signature cannot open a logical body for the caller.",
        ),
        Some(Cause::TraitSignature | Cause::TraitGuarantee(_)) => Failure::new(
            200,
            "this method's `needs` and `gives` are not the contract its trait declares",
            "State the trait's contract, or the same with its logic fns unfolded. A different guarantee belongs in a separate method.",
        ),
        None => match e.rule {
            Rule::ElabHole => Failure::new(
                312,
                "no fact in scope proves what this needs",
                "Establish the fact before this point with `needs` or an `assert`, or pass its proof.",
            ),
            Rule::StaticAlign => Failure::new(
                crate::codes::NOT_BUILT.0,
                format!(
                    "a static is aligned to at most {}",
                    proverb_target::STATIC_ALIGN
                ),
                "Give its type a smaller alignment, or keep the value in a local or on the heap.",
            ),
            Rule::TypeExact => Failure::new(
                crate::codes::NAMES_RECORDS.0,
                "a type here has an argument that holds typed records, which generic code can't take",
                "Generic code may store what it is given, and memory can't record this type. Write a function that names the type, or take the value apart first.",
            ),
            Rule::CheckHold | Rule::CheckApart => Failure::new(
                307,
                format!("conflicting borrows: {}", e.detail),
                "Use the alias, or end its block before accessing an overlapping place.",
            ),
            _ => compiler_bug(e),
        },
    }
}

/// The checker rejected what the compiler produced from an accepted
/// source program without a source-level reason: the compiler's fault
/// (`design/diagnostics.md`). Name the broken rule for the report.
fn compiler_bug(e: &CoreError) -> Failure {
    Failure::new(
        crate::codes::COMPILER_BUG.0,
        format!(
            "the compiler produced a program its own checker rejects (rule `{}`: {})",
            e.rule.id(),
            e.detail
        ),
        crate::codes::COMPILER_BUG_HELP,
    )
}

/// A program that needs an instance it may not have. One at a type that nests
/// too deep (`gen.recursion`) is reported at the call that asks for it, or at
/// the nearest one before it that the program wrote. One that hands out the
/// bytes of a mem block that has none (`mem.block.uninit`) is reported where
/// the program says which block it is.
pub fn rejected(
    found: &proverb_core::generics::instances::Rejected,
    origins: &[FnOrigins],
    resolved: &proverb_resolve::Resolved,
) -> Result<(u32, Diagnostic), Failure> {
    use proverb_core::generics::instances::{Limit, NESTING, Needs, Step};
    let last = |name: &str| name.rsplit("::").next().unwrap_or(name).to_string();
    let at = |name: &str, types: &[String]| match types {
        [] => format!("`{}`", last(name)),
        types => format!("`{}<{}>`", last(name), types.join(", ")),
    };
    let nests = format!("nests more than {NESTING} deep");
    if let Limit::Block(bad) = found.limit {
        return bad_block(found, bad, origins, resolved);
    }
    let message = match (found.limit, found.steps.first().map(|s| &s.needs)) {
        (Limit::Nesting, Some(Needs::Function { name, .. })) => {
            format!("this needs `{}` at a type that {nests}", last(name))
        }
        (Limit::Nesting, Some(Needs::Drop { name, .. })) => {
            format!("this ends a `{}` whose type {nests}", last(name))
        }
        (Limit::Nesting, Some(Needs::Bytes { .. } | Needs::Members)) => {
            format!("this needs the members of a type that {nests}")
        }
        (Limit::Nesting, None) => {
            format!(
                "`{}` is needed at a type that {nests}",
                last(&found.function)
            )
        }
        (Limit::Instances | Limit::Block(_), _) => {
            format!("`{}` is needed at a million types", last(&found.function))
        }
    };
    let help = "Keep the type argument unchanged on the recursive path, or move the changing part into a value.";
    let place = found.steps.iter().enumerate().find_map(|(i, step)| {
        let origin = origins.iter().find(|o| o.name == step.function)?;
        Some((i, step, origin))
    });
    let Some((i, step, origin)) = place else {
        return Err(Failure::new(
            crate::codes::GROWING_RECURSION.0,
            message,
            help,
        ));
    };
    // The same need in the steps before this one shows how the type grows.
    let named = |s: &Step| match &s.needs {
        Needs::Function { name, types } => Some(("needs", name.clone(), at(name, types))),
        Needs::Drop { name, types } => {
            Some(("ends", name.clone(), format!("a {}", at(name, types))))
        }
        Needs::Bytes { .. } | Needs::Members => None,
    };
    let (does, name) = named(step).map_or(("", None), |(does, name, _)| (does, Some(name)));
    let before = found.steps[i..].iter();
    let before = before.filter(|s| s.function == step.function && s.path == step.path);
    let before = before.filter_map(named);
    let before = before.filter(|(_, n, _)| Some(n) == name.as_ref());
    let mut before: Vec<String> = before.map(|(_, _, at)| at).collect();
    before.reverse();
    before.dedup();
    let label = match before.as_slice() {
        [first, second, _, ..] => format!("this {does} {first}, then {second}, and so on"),
        [.., one] => format!("this {does} {one}"),
        [] => "the type's members are passed along here".to_string(),
    };
    let span = step_span(step, origin, resolved);
    let d = Diagnostic::new(crate::codes::GROWING_RECURSION, message, span, label).help(help);
    Ok((origin.file, d))
}

/// Where the program has the need of `step`, in the function `origin`.
fn step_span(
    step: &proverb_core::generics::instances::Step,
    origin: &FnOrigins,
    resolved: &proverb_resolve::Resolved,
) -> proverb_syntax::Span {
    let node = origin.origins.value_at(&step.path).unwrap_or(origin.decl);
    let tree = &resolved.world.files[origin.file as usize].parsed.tree;
    tree.node(node.0).span()
}

/// The bytes of a mem block that no program may have (`mem.block.uninit`),
/// where the program says which block it is: the last of the steps.
fn bad_block(
    found: &proverb_core::generics::instances::Rejected,
    bad: proverb_core::generics::instances::BadBlock,
    origins: &[FnOrigins],
    resolved: &proverb_resolve::Resolved,
) -> Result<(u32, Diagnostic), Failure> {
    use proverb_core::generics::instances::{BadBlock, Needs};
    let block = match found.steps.first().map(|s| &s.needs) {
        Some(Needs::Bytes { name, types }) => {
            let name = name.rsplit("::").next().unwrap_or(name);
            format!("a `{name}<{}>`", types.join(", "))
        }
        _ => "a mem block".to_string(),
    };
    let (message, help) = match bad {
        BadBlock::NoBytes => (
            format!("this lends the bytes of {block}, which has none"),
            "Give the block a size of at least 1.",
        ),
        BadBlock::Alignment(n) => (
            format!(
                "this lends the bytes of {block}, whose alignment {n} is not a power of two of at most 2^28"
            ),
            "Give the block an alignment that is a power of two of at most 2^28.",
        ),
    };
    let place = found.steps.iter().rev().find_map(|step| {
        let origin = origins.iter().find(|o| o.name == step.function)?;
        Some((step, origin))
    });
    let Some((step, origin)) = place else {
        return Err(Failure::new(crate::codes::NOT_BUILT.0, message, help));
    };
    let span = step_span(step, origin, resolved);
    let label = match bad {
        BadBlock::NoBytes => "the block has no bytes",
        BadBlock::Alignment(_) => "no block has this alignment",
    };
    let d = Diagnostic::new(crate::codes::NOT_BUILT, message, span, label).help(help);
    Ok((origin.file, d))
}
