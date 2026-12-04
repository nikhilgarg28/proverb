//! Source text to syntax tree, and the form every diagnostic takes.
//!
//! `parse` never fails: it returns a tree that holds every token of the
//! source, and the diagnostics for whatever in it is not Proverb. The
//! grammar accepted is written out in `GRAMMAR.md`.

pub mod codes;
pub mod configuration;
pub mod diag;
mod exprs;
mod items;
pub mod kind;
pub mod lex;
mod parser;
mod pats;
pub mod tree;
mod types;

pub use diag::{Code, Diagnostic, Related, Source, Span, render_json, render_text};
pub use kind::Kind;
pub use tree::{Node, Tree};

#[derive(Clone)]
pub struct Parsed {
    pub tree: Tree,
    /// in the order of the source
    pub diags: Vec<Diagnostic>,
    /// where each comment is
    pub comments: Vec<Span>,
}

/// Parse one source file.
pub fn parse(text: &str) -> Parsed {
    parse_file(text, false)
}

/// Parse a manifest crate's source, including explicit module declarations.
pub fn parse_module(text: &str) -> Parsed {
    parse_file(text, true)
}

fn parse_file(text: &str, explicit_modules: bool) -> Parsed {
    let lexed = lex::lex(text);
    let mut p = parser::P::new(text, &lexed.toks, lexed.diags);
    p.explicit_modules = explicit_modules;
    p.file();
    let (tree, mut diags) = p.finish();
    diags.sort_by_key(|d| d.primary.span.start);
    Parsed {
        tree,
        diags,
        comments: lexed.comments,
    }
}
