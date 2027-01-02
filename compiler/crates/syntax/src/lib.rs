//! Source text to syntax tree, and the form every diagnostic takes.
//!
//! `parse` never fails: it returns a tree that holds every token of the
//! source, and the diagnostics for whatever in it is not Proverb. The
//! grammar accepted is written out in `GRAMMAR.md`.

mod builtin;
mod change;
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
pub mod macros;
mod parser;
mod revision;
mod source_text;
pub use revision::{reparse_module, reparse_module_at, reparse_revision};
pub use source_text::SourceText;
mod pats;
pub mod tree;
mod types;

pub use change::Change;
pub use diag::{
    Code, Diagnostic, Expansion, Names, Origin, Related, Source, SourceMap, Span, render_json,
    render_text,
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
    pub ordinals: Option<std::sync::Arc<[(u32, u32)]>>,
}

impl Parsed {
    /// Only raw, clean parses are independent of configuration. The
    /// wire format cannot restore siblings removed during selection or
    /// the original ordinals of declarations that remain.
    pub fn encode_clean(&self) -> Option<Vec<u8>> {
        if self.ordinals.is_some() || !self.diags.is_empty() || self.tree.is_empty() {
            return None;
        }
        let mut bytes =
            Vec::with_capacity(4 + tree::ROW * self.tree.len() + 8 * self.comments.len());
        bytes.extend((self.tree.len() as u32).to_le_bytes());
        for elem in self.tree.flat().iter() {
            bytes.extend(elem.kind.tag());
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
        Self::read(text, bytes, None)
    }

    /// Keep validated syntax in its packed representation for indexed reads.
    pub fn decode_library(text: &str, bytes: bytes::Bytes) -> Option<Self> {
        Self::read(text, &bytes, Some(&bytes))
    }

    fn read(text: &str, bytes: &[u8], image: Option<&bytes::Bytes>) -> Option<Self> {
        fn word(bytes: &[u8]) -> u32 {
            u32::from_le_bytes(bytes[..4].try_into().expect("one encoded word"))
        }
        let (count, bytes) = bytes.split_at_checked(4)?;
        let count = word(count);
        let (nodes, comments) = bytes.split_at_checked((count as usize).checked_mul(tree::ROW)?)?;
        let mut elems = Vec::with_capacity(if image.is_some() { 0 } else { count as usize });
        let mut ends = vec![count];
        for (i, node) in nodes.as_chunks::<{ tree::ROW }>().0.iter().enumerate() {
            let i = i as u32;
            while ends.last() == Some(&i) {
                ends.pop();
            }
            let elem = tree::Elem::read(node)?;
            let tree::Elem {
                kind,
                start,
                end,
                next,
            } = elem;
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
            if image.is_none() {
                elems.push(elem);
            }
        }
        let (comments, rest) = comments.as_chunks::<8>();
        if count == 0 || !rest.is_empty() {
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
            tree: match image {
                Some(image) => Tree::image(image.slice_ref(nodes)),
                None => Tree::new(elems),
            },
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
/// Other attributes hold tokens alone, a `FieldCheck`, a `Decidable` or a `ReprAlign`.
pub fn decreases_measure(attr: Node<'_>) -> Option<Node<'_>> {
    if attr.kind() != Kind::Attr {
        return None;
    }
    attr.children().find(|c| {
        !c.is_token()
            && !matches!(
                c.kind(),
                Kind::FieldCheck | Kind::Decidable | Kind::ReprAlign
            )
    })
}

/// The fixed layout in a selected declaration. An alignment alone
/// leaves the representation unspecified.
pub fn fixed_repr<'a>(decl: Node<'a>, text: &SourceText) -> Option<Node<'a>> {
    decl.children()
        .filter(|c| c.kind() == Kind::Attr)
        .find_map(|a| {
            let mut words = a.children().filter(|c| c.kind() == Kind::Ident);
            if words.next()?.text(text) != "repr" {
                return None;
            }
            words.next().filter(|w| w.text(text) != "align")
        })
}

/// The integer in a selected enum layout and whether it follows `C`.
pub fn declared_tag<'a>(decl: Node<'a>, text: &SourceText) -> Option<(Node<'a>, bool)> {
    if decl.kind() != Kind::EnumItem {
        return None;
    }
    decl.children()
        .filter(|c| c.kind() == Kind::Attr)
        .find_map(|a| {
            let mut words = a.children().filter(|c| c.kind() == Kind::Ident);
            if words.next()?.text(text) != "repr" {
                return None;
            }
            let first = words.next()?;
            if first.text(text) == "C" {
                Some((words.next()?, true))
            } else {
                Some((first, false))
            }
        })
}

/// The alignment that a declaration asks for with `#[repr(align(e))]`
/// (`layout.repr.align`).
pub fn declared_align(decl: Node<'_>) -> Option<Node<'_>> {
    let mut attrs = decl.children().filter(|c| c.kind() == Kind::Attr);
    let align = attrs.find_map(|a| a.child(Kind::ReprAlign))?;
    align.children().find(|c| !c.is_token())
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

/// The magnitude and suffix of an integer token after removing digit
/// separators. Retain the suffix even for a magnitude outside u128.
pub fn integer_parts(s: &str) -> (Option<u128>, &str) {
    let (radix, body) = if let Some(r) = s.strip_prefix("0x") {
        (16, r)
    } else if let Some(r) = s.strip_prefix("0o") {
        (8, r)
    } else if let Some(r) = s.strip_prefix("0b") {
        (2, r)
    } else {
        (10, s)
    };
    // a suffix starts at an `i` or `u`, or an `f` in a decimal number
    let cut = body
        .char_indices()
        .find(|(_, c)| *c == 'i' || *c == 'u' || (radix == 10 && *c == 'f'))
        .map_or(body.len(), |(i, _)| i);
    let (digits, suffix) = body.split_at(cut);
    (u128::from_str_radix(digits, radix).ok(), suffix)
}

#[cfg(test)]
mod image_tests {
    use super::*;

    #[test]
    fn library_nodes_remain_packed_and_validate_before_use() {
        let text = "fn a() -> bool { true } // é";
        let input = parse(text);
        let bytes = input.encode_clean().unwrap();
        let mut restored = Parsed::decode_library(text, bytes.clone().into()).unwrap();
        let nodes = |p: &Parsed| {
            p.tree
                .all()
                .map(|n| (n.kind(), n.index(), n.span(), n.end_index()))
                .collect::<Vec<_>>()
        };
        assert_eq!(nodes(&restored), nodes(&input));
        assert_eq!(restored.comments, input.comments);
        assert!(!restored.tree.root().has_error());
        let len = input.tree.len();
        assert_eq!(restored.tree.image_work(), (len, 0));
        let original = restored.clone();
        restored
            .tree
            .append_items(&parse("fn b() {}").tree, text.len() as u32);
        assert!(restored.tree.len() > len);
        assert_eq!(original.encode_clean().unwrap(), bytes);
        assert_eq!(original.tree.image_work(), (len, len));
        // Invalid tag, broken nesting and a non-character boundary in an
        // otherwise unrequested row must all fail at load time.
        let last = 4 + (len - 1) * tree::ROW;
        for (at, data) in [
            (last, vec![255; 2]),
            (last + 10, vec![0; 4]),
            (last + 6, ((text.len() - 1) as u32).to_le_bytes().to_vec()),
        ] {
            let mut bad = bytes.clone();
            bad[at..at + data.len()].copy_from_slice(&data);
            assert!(Parsed::decode_clean(text, &bad).is_none());
            assert!(Parsed::decode_library(text, bad.into()).is_none());
        }
    }
}
