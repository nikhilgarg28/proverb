//! Token quotation for built-in macros. Input subtrees and interpolated
//! identifiers keep their token boundaries. Only literal template fragments
//! pass through the lexer. The parser consumes the resulting tokens directly.
use crate::{Kind, Node, Tree, lex, parser::P};

/// A stream owns one slab of token spellings. Offsets refer to that slab,
/// just like the lexer's tokens. Splicing copies ranges, never individual
/// heap-allocated names, and cannot change token kinds or fuse neighbours.
#[derive(Default)]
pub struct Tokens {
    spellings: String,
    tokens: Vec<lex::Tok>,
}

impl Tokens {
    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// The length of the text the tokens are spelled in, separators
    /// included: where the next splice starts.
    pub fn text_len(&self) -> u32 {
        self.spellings.len() as u32
    }

    fn push(&mut self, kind: Kind, spelling: &str, joint: bool) {
        if !joint {
            self.spellings.push(' ');
        }
        let start = self.spellings.len() as u32;
        self.spellings.push_str(spelling);
        self.tokens.push(lex::Tok {
            kind,
            start,
            end: self.spellings.len() as u32,
        });
    }

    /// Fixed syntax in a macro definition, never an interpolated program.
    pub fn literal(fragment: &'static str) -> Self {
        let lexed = lex::lex(fragment);
        assert!(lexed.diags.is_empty() && lexed.comments.is_empty());
        let mut result = Self::default();
        let mut last = None;
        for t in lexed.toks {
            if t.kind == Kind::Eof {
                break;
            }
            result.push(
                t.kind,
                &fragment[t.start as usize..t.end as usize],
                last == Some(t.start),
            );
            last = Some(t.end);
        }
        result
    }

    pub fn splice(&mut self, other: &Self) {
        let base = self.spellings.len() as u32;
        self.spellings.push_str(&other.spellings);
        self.tokens.extend(other.tokens.iter().map(|t| lex::Tok {
            kind: t.kind,
            start: t.start + base,
            end: t.end + base,
        }));
    }

    /// The type parameter that stands for a parameter of closure type. Its
    /// name can't be written in a program.
    pub fn closure(suffix: &str) -> Self {
        let mut result = Self::default();
        result.push(Kind::Ident, &format!("$Closure{suffix}"), false);
        result
    }

    pub fn ident(name: impl AsRef<str>) -> Self {
        let name = name.as_ref();
        assert!(
            name.chars().next().is_some_and(lex::is_ident_start)
                && name.chars().all(lex::is_ident_part)
                && name != "_"
                && Kind::keyword(name).is_none()
        );
        let mut result = Self::default();
        result.push(Kind::Ident, name, false);
        result
    }

    pub fn index(index: usize) -> Self {
        let mut result = Self::default();
        result.push(Kind::Int, &index.to_string(), false);
        result
    }

    /// Copy tokens, preserving adjacency within the subtree. Trivia, such
    /// as a line comment preceding a generic default, cannot eat a splice.
    pub fn capture(node: Node<'_>, text: &str) -> Self {
        Self::capture_with(node, text, |_| None)
    }

    /// Replace selected tokens by declaration identity, retaining adjacency
    /// for the untouched tokens (including operators and numeric suffixes).
    pub fn capture_with(node: Node<'_>, text: &str, replace: impl Fn(u32) -> Option<Self>) -> Self {
        fn visit(
            stream: &mut Tokens,
            node: Node<'_>,
            text: &str,
            end: &mut Option<u32>,
            replace: &impl Fn(u32) -> Option<Tokens>,
        ) {
            if let Some(tokens) = replace(node.index()) {
                stream.splice(&tokens);
                *end = Some(node.span().end);
                return;
            }
            if node.is_token() {
                stream.push(
                    node.kind(),
                    node.text(text),
                    *end == Some(node.span().start),
                );
                *end = Some(node.span().end);
            } else {
                for child in node.children() {
                    visit(stream, child, text, end, replace);
                }
            }
        }
        let mut result = Self::default();
        visit(&mut result, node, text, &mut None, &replace);
        result
    }

    /// On failure neither the original tree nor its storage is modified.
    pub fn append_items(
        self,
        tree: &mut Tree,
        storage: &mut String,
    ) -> Result<(), Vec<crate::Diagnostic>> {
        self.append_in_mode(tree, storage, false)
    }

    /// Parse generated items in the same import grammar as the enclosing file.
    pub fn append_in_mode(
        self,
        tree: &mut Tree,
        storage: &mut String,
        modules: bool,
    ) -> Result<(), Vec<crate::Diagnostic>> {
        if self.is_empty() {
            return Ok(());
        }
        let Self {
            spellings: mut backing,
            mut tokens,
        } = self;
        // Each splice begins with one separator. Start the expansion on
        // a fresh line without shifting any of the recorded token spans.
        backing.replace_range(..1, "\n");
        let end = backing.len() as u32;
        tokens.push(lex::Tok {
            kind: Kind::Eof,
            start: end,
            end,
        });
        let mut parser = P::new(&backing, &tokens, vec![]);
        parser.explicit_modules = modules;
        parser.direct_captures = modules;
        parser.file();
        let (suffix, errors) = parser.finish();
        if !errors.is_empty() {
            return Err(errors);
        }
        tree.append_items(&suffix, storage.len() as u32);
        storage.push_str(&backing);
        Ok(())
    }
}

/// Quote fixed syntax and splice token streams in brackets. Literal
/// fragments are tokenized once per template site.
#[macro_export]
macro_rules! quote {
    (@part $out:ident $fragment:literal) => {{
        static PART: std::sync::OnceLock<$crate::expansion::Tokens> = std::sync::OnceLock::new();
        $out.splice(PART.get_or_init(|| $crate::expansion::Tokens::literal($fragment)));
    }};
    (@part $out:ident [$value:expr]) => {
        $out.splice(&$value);
    };
    ($($part:tt)+) => {{
        let mut out = $crate::expansion::Tokens::default();
        $($crate::quote!(@part out $part);)+
        out
    }};
}

/// Replace disjoint expressions or function items without reparsing the selected module.
/// Selection has already normalized attributes and removed inactive items.
/// Remap both text and tree offsets, including pre-selection ordinals.
pub fn expand_expressions(
    parsed: &mut crate::Parsed,
    text: &mut String,
    mut edits: Vec<(u32, Tokens, Tokens)>,
    remap: impl FnOnce(&[u32], &dyn Fn(u32) -> u32),
) -> bool {
    if edits.is_empty() || !parsed.diags.is_empty() {
        return false;
    }
    edits.sort_by_key(|e| e.0);
    let mut source = String::new();
    let mut suffix = Tokens::default();
    let mut tree = Tree { elems: Vec::new() };
    let mut shifts = vec![(0, 0i64)];
    let mut indices = vec![0; parsed.tree.len() + 1];
    let mut retained = Vec::new();
    let mut prev = 0;
    let mut edits = edits.into_iter().peekable();
    let mut i = 0;
    while i < parsed.tree.len() {
        indices[i] = tree.len() as u32;
        let node = parsed.tree.node(i as u32);
        let Some((_, mut replacement, decl)) = edits.next_if(|e| e.0 == i as u32) else {
            retained.push(i);
            tree.elems.push(parsed.tree.elems[i]);
            i += 1;
            continue;
        };
        let span = node.span();
        if span.start < prev
            || !matches!(
                node.kind(),
                Kind::ClosureExpr | Kind::MethodCall | Kind::CallExpr | Kind::FnItem | Kind::Block
            )
        {
            return false;
        }
        source.push_str(&text[prev as usize..span.start as usize]);
        let end = replacement.text_len();
        replacement.tokens.push(lex::Tok {
            kind: Kind::Eof,
            start: end,
            end,
        });
        let mut parser = P::new(&replacement.spellings, &replacement.tokens, vec![]);
        parser.explicit_modules = true;
        parser.direct_captures = true;
        if node.kind() == Kind::FnItem {
            parser.item();
            // A scoped variant may be paired with the original method
            // in the same trait or implementation.
            if parser.at(Kind::Fn) {
                parser.item();
            }
        } else if node.kind() == Kind::Block {
            parser.block();
        } else {
            parser.expr();
        }
        if !parser.at(Kind::Eof) {
            return false;
        }
        let (expr, errors) = parser.finish();
        if !errors.is_empty() {
            return false;
        }
        let base = tree.len() as u32;
        for mut elem in expr.elems {
            elem.next += base;
            elem.start += source.len() as u32;
            elem.end += source.len() as u32;
            tree.elems.push(elem);
        }
        source.push_str(&replacement.spellings);
        source.extend(text[span.start as usize..span.end as usize].matches('\n'));
        prev = span.end;
        shifts.push((prev, source.len() as i64 - i64::from(prev)));
        suffix.splice(&decl);
        i = node.end_index() as usize;
    }
    if edits.next().is_some() {
        return false;
    }
    indices[i] = tree.len() as u32;
    let translate = |at: u32| {
        let k = shifts.partition_point(|s| s.0 <= at);
        (i64::from(at) + shifts[k - 1].1) as u32
    };
    for i in retained {
        let old = parsed.tree.elems[i];
        let elem = &mut tree.elems[indices[i] as usize];
        elem.start = translate(old.start);
        elem.end = translate(old.end);
        elem.next = indices[old.next as usize];
    }
    source.push_str(&text[prev as usize..]);
    if suffix.append_in_mode(&mut tree, &mut source, true).is_err() {
        return false;
    }
    for (at, _) in parsed.ordinals.iter_mut().flatten() {
        *at = translate(*at);
    }
    remap(&indices, &translate);
    parsed.tree = tree;
    parsed.comments.clear();
    *text = source;
    true
}

/// Lower a closure parameter to a callable interface shared by declarations,
/// overrides and forwarding functions. The anonymous binder is a token that
/// cannot be spelled by source programs. Its origin survives token splicing.
pub fn closure_parameter(
    tree: &Tree,
    item: Node<'_>,
    text: &str,
    refers: impl Fn(Node<'_>, Node<'_>) -> bool,
) -> Option<(u32, Tokens, Tokens)> {
    use Kind as K;
    let params = item.child(K::Params)?;
    let (pos, param) = params
        .children()
        .filter(|p| p.kind() == K::Param)
        .enumerate()
        .find(|(_, p)| p.child(K::ClosureType).is_some())?;
    let ty = param.child(K::ClosureType)?;
    let binding = param.child(K::Ident)?;
    let name = Tokens::capture(binding, text);
    let mut iface = String::from("Invoke");
    let mut args = Tokens::default();
    for input in ty.children().filter(|p| p.kind() == K::Param) {
        let mut t = input.children().find(|n| !n.is_token())?;
        if t.kind() == K::RefType {
            iface.push(if t.child(K::Mut).is_some() { 'M' } else { 'S' });
            t = t.children().find(|n| !n.is_token())?;
        } else {
            iface.push('V');
        }
        let arg = Tokens::capture(t, text);
        args.splice(&crate::quote!([arg] ","));
    }
    // A fresh output, absent from all inputs, is determined by the
    // callback implementation. Project it so the solver can use its
    // bounds even in calls with no expected result type.
    let gs = item.child(K::Generics);
    let output = ty.child(K::Arrow).and_then(|_| ty.children().last());
    let projected = gs.and_then(|g| {
        g.children().find(|p| {
            let Some(id) = p.child(K::Ident) else {
                return false;
            };
            p.kind() == K::GenericParam
                && p.span() == id.span()
                && matches!(
                    iface.as_str(),
                    "InvokeV" | "InvokeVV" | "InvokeS" | "InvokeSS"
                )
                && output.is_some_and(|o| o.text(text) == id.text(text))
                && (params.index()..params.end_index())
                    .map(|i| tree.node(i))
                    .filter(|n| n.kind() == K::Ident && n.text(text) == id.text(text))
                    .count()
                    == 1
        })
    });
    let result = if projected.is_some() {
        iface.push_str("Output");
        Tokens::default()
    } else if ty.child(K::Arrow).is_some() {
        Tokens::capture(ty.children().last()?, text)
    } else {
        Tokens::literal("()")
    };
    let interface = Tokens::ident(iface);
    let generic = Tokens::closure(&pos.to_string());
    let bound = crate::quote!([generic] ": ::std::ops::" [interface] "<" [args] [result] ">");
    let function = item.child(K::Ident)?;
    let mut declarations = Tokens::default();
    // Mandatory anonymous parameters precede any defaulted parameters.
    for g in gs
        .into_iter()
        .flat_map(|g| g.children())
        .filter(|g| !g.is_token())
    {
        if projected.is_some_and(|p| p.index() == g.index()) {
            continue;
        }
        let g = Tokens::capture(g, text);
        declarations.splice(&crate::quote!(","[g]));
    }
    let mut forwarded = Vec::new();
    let mut bindings = vec![binding];
    let mut mutable = Vec::new();
    let (needs_at, needs) = borrow_needs(item, text, &generic)?;
    let calls: Vec<_> = item
        .child(K::Block)
        .into_iter()
        .flat_map(|b| b.index()..b.end_index())
        .filter_map(|i| {
            let call = tree.node(i);
            if call.kind() == K::LetStmt
                && let Some(value) = call.child(K::PathExpr)
                && bindings.iter().any(|&b| refers(value, b))
                && let Some(pattern) = call.child(K::IdentPat)
                && let Some(alias) = pattern.child(K::Ident)
            {
                bindings.push(alias);
                if pattern.span() == alias.span() {
                    mutable.push(alias.index());
                }
            }
            if matches!(call.kind(), K::CallExpr | K::MethodCall)
                && call
                    .child(K::Args)?
                    .children()
                    .any(|n| n.kind() == K::PathExpr && bindings.iter().any(|&b| refers(n, b)))
            {
                let base = call.children().next()?;
                let written = if call.kind() == K::MethodCall {
                    call.child(K::GenericArgs)
                } else {
                    base.child(K::GenericArgs)
                        .or_else(|| base.children().last()?.child(K::GenericArgs))
                };
                if let Some(open) = written.and_then(|n| n.children().next()) {
                    forwarded.push(open.index());
                }
            }
            if call.kind() != K::CallExpr {
                return None;
            }
            let base = call.children().next()?;
            (base.kind() == K::PathExpr && bindings.iter().any(|&b| refers(base, b)))
                .then_some(base.index())
        })
        .collect();
    let def = Tokens::capture_with(item, text, |i| {
        if mutable.contains(&i) {
            let alias = Tokens::capture(tree.node(i), text);
            return Some(crate::quote!("mut"[alias]));
        }
        if i == function.index() {
            let f = Tokens::capture(function, text);
            return Some(crate::quote!([f] "<" [bound] [declarations] ">"));
        }
        if gs.is_some_and(|g| g.index() == i) {
            return Some(Tokens::default());
        }
        if i == param.index() {
            return Some(crate::quote!("mut" [name] ":" [generic]));
        }
        if projected.is_some_and(|p| {
            tree.node(i).kind() == K::Ident
                && p.child(K::Ident).is_some_and(|id| refers(tree.node(i), id))
        }) {
            return Some(crate::quote!([generic] "::Output"));
        }
        if forwarded.contains(&i) {
            return Some(crate::quote!("<" [generic] ","));
        }
        if calls.contains(&i) {
            let callee = Tokens::capture(tree.node(i), text);
            return Some(crate::quote!([callee] ".invoke"));
        }
        (i == needs_at).then(|| crate::quote!([needs]))
    });
    Some((item.index(), def, Tokens::default()))
}

/// The function `item` also borrows what its closure parameter needs, the
/// `Needs` of the type parameter `callback`: the node to replace, and what
/// replaces it. The entry comes last, so those written keep their positions.
pub fn borrow_needs(item: Node<'_>, text: &str, callback: &Tokens) -> Option<(u32, Tokens)> {
    use Kind as K;
    if let Some(needs) = item.child(K::Needs) {
        let entries: Vec<_> = needs.children().collect();
        let close = entries.last()?;
        let comma = match entries.iter().rev().nth(1)?.kind() {
            K::Comma | K::LParen => Tokens::default(),
            _ => crate::quote!(","),
        };
        return Some((
            close.index(),
            crate::quote!([comma] "&" [callback] "::Needs )"),
        ));
    }
    let next = item
        .children()
        .find(|n| matches!(n.kind(), K::Gives | K::Block | K::Semi))?;
    // Only the first token stands for the block, whose own tokens are
    // rewritten too.
    let at = if next.is_token() {
        next
    } else {
        next.children().next()?
    };
    let token = Tokens::capture(at, text);
    Some((
        at.index(),
        crate::quote!("needs(&" [callback] "::Needs)" [token]),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splices_preserve_tokens_and_reject_incomplete_items_atomically() {
        let mut text = "struct S<T // comment\n : Copy> {}".to_owned();
        let mut tree = crate::parse(&text).tree;
        let original = tree.len();
        let decl = tree.root().child(Kind::StructItem).unwrap();
        let mut expansion = Tokens::literal("struct");
        expansion.splice(&Tokens::ident("Alias"));
        expansion.splice(&Tokens::capture(decl.child(Kind::Generics).unwrap(), &text));
        expansion.splice(&Tokens::literal("{}"));
        expansion.append_items(&mut tree, &mut text).unwrap();
        assert_eq!(tree.node(original as u32).kind(), Kind::StructItem);
        assert_eq!(
            tree.node(original as u32)
                .child(Kind::Ident)
                .unwrap()
                .text(&text),
            "Alias"
        );
        let before = (tree.len(), text.clone());
        assert!(
            Tokens::literal("impl {")
                .append_items(&mut tree, &mut text)
                .is_err()
        );
        assert_eq!((tree.len(), text), before);
    }
}
