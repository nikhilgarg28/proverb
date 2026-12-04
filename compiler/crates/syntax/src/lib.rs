//! Source text to syntax tree, and the form every diagnostic takes.
//!
//! `parse` never fails: it returns a tree that holds every token of the
//! source, and the diagnostics for whatever in it is not Proverb. The
//! grammar accepted is written out in `GRAMMAR.md`.

pub mod codes;
pub mod diag;
mod exprs;
mod items;
pub mod kind;
pub mod lex;
mod parser;
mod pats;
pub mod shown;
pub mod tree;
mod types;

pub use diag::{Code, Diagnostic, Related, Source, Span, render_json, render_text};
pub use kind::Kind;
pub use shown::Shown;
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
/// The type of an expression, as a macro places it: `ꞏtypeof(e)`, a path
/// type whose name only generated code can write, with the expression as
/// its value argument. `e` is typed where it is placed and not evaluated.
pub const TYPEOF: &str = "\u{A78F}typeof";

/// The expression of a `ꞏtypeof(e)` type, if `n` is one.
pub fn typeof_operand<'t>(n: Node<'t>, text: &str) -> Option<Node<'t>> {
    if n.kind() != Kind::PathType {
        return None;
    }
    let segs: Vec<Node> = n.children().filter(|c| c.kind() == Kind::PathSeg).collect();
    let [seg] = segs.as_slice() else {
        return None;
    };
    if seg.child(Kind::Ident)?.text(text) != TYPEOF {
        return None;
    }
    let args = n.child(Kind::ValueArgs)?;
    let exprs: Vec<Node> = args.children().filter(|c| !c.is_token()).collect();
    match exprs.as_slice() {
        [e] => Some(*e),
        _ => None,
    }
}

pub fn parse(text: &str) -> Parsed {
    let lexed = lex::lex(text);
    let mut p = parser::P::new(text, &lexed.toks, lexed.diags);
    p.file();
    let (tree, mut diags) = p.finish();
    diags.sort_by_key(|d| d.primary.span.start);
    Parsed {
        tree,
        diags,
        comments: lexed.comments,
    }
}
