//! Token quotation for built-in macros. Input subtrees and interpolated
//! identifiers keep their token boundaries. Only literal template fragments
//! pass through the lexer. The parser consumes the resulting tokens directly.
use crate::{Kind, Node, Tree, lex, parser::P};

#[derive(Clone)]
struct Token {
    kind: Kind,
    spelling: String,
    joint: bool,
}

#[derive(Clone, Default)]
pub struct Tokens(Vec<Token>);

impl Tokens {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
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
            result.0.push(Token {
                kind: t.kind,
                spelling: fragment[t.start as usize..t.end as usize].into(),
                joint: last == Some(t.start),
            });
            last = Some(t.end);
        }
        result
    }

    pub fn splice(&mut self, tokens: &Self) {
        self.0.extend_from_slice(&tokens.0);
    }

    pub fn ident(name: impl Into<String>) -> Self {
        let spelling = name.into();
        assert!(
            spelling.chars().next().is_some_and(lex::is_ident_start)
                && spelling.chars().all(lex::is_ident_part)
                && spelling != "_"
                && Kind::keyword(&spelling).is_none()
        );
        Self(vec![Token {
            kind: Kind::Ident,
            spelling,
            joint: false,
        }])
    }

    pub fn index(index: usize) -> Self {
        Self(vec![Token {
            kind: Kind::Int,
            spelling: index.to_string(),
            joint: false,
        }])
    }

    /// Copy tokens, preserving adjacency within the subtree. Trivia, such
    /// as a line comment preceding a generic default, cannot eat a splice.
    pub fn capture(node: Node<'_>, text: &str) -> Self {
        fn visit(stream: &mut Tokens, node: Node<'_>, text: &str, end: &mut Option<u32>) {
            if node.is_token() {
                stream.0.push(Token {
                    kind: node.kind(),
                    spelling: node.text(text).into(),
                    joint: *end == Some(node.span().start),
                });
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

    /// Allocate the same byte-addressed spelling storage used by Node::text.
    /// On failure neither the original tree nor its storage is modified.
    pub fn append_items(
        self,
        tree: &mut Tree,
        storage: &mut String,
    ) -> Result<(), Vec<crate::Diagnostic>> {
        let mut backing = String::new();
        let mut tokens = Vec::with_capacity(self.0.len() + 1);
        for t in self.0 {
            if !t.joint {
                backing.push(if backing.is_empty() { '\n' } else { ' ' });
            }
            let start = backing.len() as u32;
            backing.push_str(&t.spelling);
            tokens.push(lex::Tok {
                kind: t.kind,
                start,
                end: backing.len() as u32,
            });
        }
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
