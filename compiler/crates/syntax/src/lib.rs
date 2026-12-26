//! Source text to syntax tree, and the form every diagnostic takes.
//!
//! `parse` never fails: it returns a tree that holds every token of the
//! source, and the diagnostics for whatever in it is not Proverb. The
//! grammar accepted is written out in `GRAMMAR.md`.

mod builtin;
pub mod codes;
pub mod configuration;
pub mod diag;
pub mod expansion;
mod exprs;
pub mod hash;
pub mod identity;
mod items;
pub mod kind;
pub mod lex;
mod parser;
mod pats;
pub mod tree;
mod types;

pub use diag::{
    Code, Diagnostic, Expansion, Origin, Related, Source, Span, render_json, render_text,
};
pub use kind::Kind;
pub use tree::{Node, Tree};

#[derive(Clone)]
pub struct Parsed {
    pub tree: Tree,
    /// in the order of the source
    pub diags: Vec<Diagnostic>,
    /// where each comment is
    pub comments: Vec<Span>,
    /// The identity ordinals of the declarations, counted before `cfg`
    /// selection (`identity::ordinals`), once a selection has been made.
    /// Without one, the tree is as parsed and is counted itself.
    pub ordinals: Option<Vec<(u32, u32)>>,
}

impl Parsed {
    /// Only raw, clean parses are independent of configuration. The
    /// wire format cannot restore siblings removed during selection or
    /// the original ordinals of declarations that remain.
    pub fn encode_clean(&self) -> Option<Vec<u8>> {
        if self.ordinals.is_some() || !self.diags.is_empty() || self.tree.is_empty() {
            return None;
        }
        let mut bytes = Vec::with_capacity(4 + 13 * self.tree.len() + 8 * self.comments.len());
        bytes.extend((self.tree.len() as u32).to_le_bytes());
        for elem in &self.tree.elems {
            bytes.push(elem.kind as u8);
            bytes.extend(elem.start.to_le_bytes());
            bytes.extend(elem.end.to_le_bytes());
            bytes.extend(elem.next.to_le_bytes());
        }
        for comment in &self.comments {
            bytes.extend(comment.start.to_le_bytes());
            bytes.extend(comment.end.to_le_bytes());
        }
        Some(bytes)
    }

    /// Validate offsets and tree nesting before accepting cached syntax.
    pub fn decode_clean(text: &str, bytes: &[u8]) -> Option<Self> {
        fn word(bytes: &[u8]) -> u32 {
            u32::from_le_bytes(bytes[..4].try_into().expect("one encoded word"))
        }
        let (count, bytes) = bytes.split_at_checked(4)?;
        let count = word(count);
        let (nodes, comments) = bytes.split_at_checked((count as usize).checked_mul(13)?)?;
        let mut elems = Vec::with_capacity(count as usize);
        let mut ends = vec![count];
        for (i, node) in nodes.as_chunks::<13>().0.iter().enumerate() {
            let i = i as u32;
            while ends.last() == Some(&i) {
                ends.pop();
            }
            let kind = Kind::from_tag(node[0])?;
            let start = word(&node[1..5]);
            let end = word(&node[5..9]);
            let next = word(&node[9..13]);
            if !(i < next && next <= *ends.last()?)
                || start > end
                || !text.is_char_boundary(start as usize)
                || !text.is_char_boundary(end as usize)
                || (kind.is_token() && next != i + 1)
                || (i == 0 && (kind != Kind::File || next != count))
            {
                return None;
            }
            if next > i + 1 {
                ends.push(next);
            }
            elems.push(tree::Elem {
                kind,
                start,
                end,
                next,
            });
        }
        let (comments, rest) = comments.as_chunks::<8>();
        if elems.is_empty() || !rest.is_empty() {
            return None;
        }
        let comments = comments
            .iter()
            .map(|span| {
                let start = word(span);
                let end = word(&span[4..]);
                (start <= end
                    && text.is_char_boundary(start as usize)
                    && text.is_char_boundary(end as usize))
                .then(|| Span::new(start, end))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            tree: Tree { elems },
            diags: vec![],
            comments,
            ordinals: None,
        })
    }
}

/// Parse one source file.
pub fn parse(text: &str) -> Parsed {
    parse_file(text, false, false)
}

/// Parse the pre-RFC 0091 module grammar for existing language fixtures.
pub fn parse_module(text: &str) -> Parsed {
    parse_file(text, true, false)
}

/// Parse a file of a standard crate (`std` or `foundation`) loaded without
/// its module roots: one source file, whose `pub use` re-exports a basic
/// from the crate below (RFC 0085 `mod.foundation.basics`).
pub fn parse_library(text: &str) -> Parsed {
    parse_with(text, false, true, false)
}

/// Parse a manifest source with RFC 0091 direct capture headers.
pub fn parse_direct_captures(text: &str) -> Parsed {
    parse_file(text, true, true)
}

fn parse_file(text: &str, explicit_modules: bool, direct_captures: bool) -> Parsed {
    parse_with(text, explicit_modules, explicit_modules, direct_captures)
}

fn parse_with(
    text: &str,
    explicit_modules: bool,
    reexports: bool,
    direct_captures: bool,
) -> Parsed {
    let lexed = lex::lex(text);
    let mut p = parser::P::new(text, &lexed.toks, lexed.diags);
    p.explicit_modules = explicit_modules;
    p.reexports = reexports;
    p.direct_captures = direct_captures;
    p.file();
    let (tree, mut diags) = p.finish();
    diags.sort_by_key(|d| d.primary.span.start);
    Parsed {
        tree,
        diags,
        comments: lexed.comments,
        ordinals: None,
    }
}

/// The manifest embedded at the start of a source file between its fences
/// (`pkg.script.frontmatter`), without them: the TOML text a single-file
/// package's manifest is read from. `None` when the file has none.
pub fn embedded_manifest(text: &str) -> Option<&str> {
    let lexed = lex::lex(text);
    let token = lexed
        .toks
        .iter()
        .take(2)
        .find(|t| t.kind == Kind::Frontmatter)?;
    let whole = &text[token.start as usize..token.end as usize];
    let body_start = whole.find('\n').map_or(whole.len(), |n| n + 1);
    let body_end = whole
        .rfind('\n')
        .filter(|&n| n + 1 > body_start)
        .unwrap_or(body_start);
    Some(&whole[body_start..body_end.max(body_start)])
}

/// The `const` mark of a path type, `const Ptr<T>` in a C import block
/// (`trust.import.types`): its first token.
pub fn const_mark(path: Node<'_>) -> Option<Node<'_>> {
    if path.kind() != Kind::PathType {
        return None;
    }
    path.children().next().filter(|t| t.kind() == Kind::Const)
}

/// The measure of `#[decreases(e)]` (`logic.fn.total`), an expression.
/// Other attributes hold tokens alone, a `Decidable` or a `ReprAlign`.
pub fn decreases_measure(attr: Node<'_>) -> Option<Node<'_>> {
    if attr.kind() != Kind::Attr {
        return None;
    }
    attr.children()
        .find(|c| !c.is_token() && !matches!(c.kind(), Kind::Decidable | Kind::ReprAlign))
}

/// The alignment that a declaration asks for with `#[repr(align(e))]`
/// (`layout.repr.align`).
pub fn declared_align(decl: Node<'_>) -> Option<Node<'_>> {
    let mut attrs = decl.children().filter(|c| c.kind() == Kind::Attr);
    let align = attrs.find_map(|a| a.child(Kind::ReprAlign))?;
    align.children().find(|c| !c.is_token())
}

/// The `u8` or `C, u8` of an enum's `#[repr(..)]` (`layout.repr.tag`).
#[derive(Clone, Copy)]
pub struct DeclaredTag<'a> {
    /// `C` is written, so the payloads lie as in a union of C.
    pub c: bool,
    /// The name of the tag's type.
    pub ty: Node<'a>,
}

/// The tag that `decl` asks for. Configuration checked the attribute's form,
/// and that an enum has it (P0296).
pub fn declared_tag<'a>(decl: Node<'a>, text: &str) -> Option<DeclaredTag<'a>> {
    let mut attrs = decl.children().filter(|c| c.kind() == Kind::Attr);
    attrs.find_map(|a| {
        let mut words = a.children().filter(|t| t.kind() == Kind::Ident);
        if words.next()?.text(text) != "repr" {
            return None;
        }
        let first = words.next()?;
        let second = words.next();
        Some(DeclaredTag {
            c: second.is_some(),
            ty: second.unwrap_or(first),
        })
    })
}

/// The `#[decidable]` of a function (`logic.decide.fn`).
pub fn decidable(function: Node<'_>) -> Option<Node<'_>> {
    function
        .children()
        .filter(|c| c.kind() == Kind::Attr)
        .find_map(|attr| attr.child(Kind::Decidable))
}

/// The proof that `#[decidable(p)]` names (`logic.decide.fn.proof`), of
/// the attribute's `Decidable`.
pub fn decidable_proof(decidable: Node<'_>) -> Option<Node<'_>> {
    decidable.children().find(|c| !c.is_token())
}
