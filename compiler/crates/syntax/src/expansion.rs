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
        fn visit(stream: &mut Tokens, node: Node<'_>, text: &str, end: &mut Option<u32>) {
            if node.is_token() {
                stream.push(
                    node.kind(),
                    node.text(text),
                    *end == Some(node.span().start),
                );
                *end = Some(node.span().end);
            } else {
                for child in node.children() {
                    visit(stream, child, text, end);
                }
            }
        }
        let mut result = Self::default();
        visit(&mut result, node, text, &mut None);
        result
    }

    /// On failure neither the original tree nor its storage is modified.
    pub fn append_items(
        self,
        tree: &mut Tree,
        storage: &mut String,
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
