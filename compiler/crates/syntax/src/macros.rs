//! Macros (`macro.fn`, `macro.template`): the item `macro fn`, templates
//! between backquotes and the splices in them.
//!
//! What a template holds is read from the type written where it stands,
//! by the name of that type. Only the result position of a `macro fn` is
//! read so far: a template that is the value of a macro whose result is
//! written `Expr<..>` is an expression.

use crate::Kind::{self, *};
use crate::codes;
use crate::diag::Diagnostic;
use crate::parser::{Closed, P};
use crate::tree::Node;

/// What the code of a template is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    Expr,
}

impl Category {
    /// The category a type of `std::macros` names, by its name as written.
    pub fn of_type_name(name: &str) -> Option<Category> {
        match name {
            "Expr" => Some(Category::Expr),
            _ => None,
        }
    }
}

/// Whether a `FnItem`-shaped node is a `macro fn`.
pub fn is_macro_item(node: Node<'_>) -> bool {
    node.kind() == MacroItem
}

impl P<'_> {
    pub(crate) fn at_macro_item(&self) -> bool {
        self.at_word(0, "macro") && self.nth(1) == Fn
    }

    /// `macro fn ..`: the word, then a function. The caller has opened the
    /// node.
    pub(crate) fn macro_item(&mut self) -> Kind {
        let word = self.open();
        self.bump();
        self.close(word, MacroWord);
        let outer = self.macro_result.take();
        self.macro_result = self.written_result();
        self.function();
        self.macro_result = outer;
        MacroItem
    }

    /// At `fn` of a `macro fn`: the category its written result names. The
    /// result is found by the `->` at bracket depth 0 before the body; an
    /// outer `Result<X, ..>` is looked through.
    fn written_result(&self) -> Option<Category> {
        let mut depth = 0usize;
        let mut at = 1;
        loop {
            match self.nth(at) {
                LParen | LBracket => depth += 1,
                RParen | RBracket => depth = depth.saturating_sub(1),
                Arrow if depth == 0 => break,
                LBrace | Semi | Eof => return None,
                _ => {}
            }
            at += 1;
        }
        at += 1;
        if self.nth(at) == Ident && self.at_word(at, "Result") && self.nth(at + 1) == Lt {
            at += 2;
        }
        (self.nth(at) == Ident)
            .then(|| Category::of_type_name(self.text_of(at)))
            .flatten()
    }

    /// At the backquote that opens a template.
    pub(crate) fn template(&mut self) -> Closed {
        let open = self.tok(0);
        let m = self.open();
        self.bump();
        let brackets = self.enter_brackets();
        match self.macro_result {
            Some(Category::Expr) => {
                if !self.at(TemplateClose) {
                    self.expr();
                }
            }
            // what it holds is not known here: its tokens stand as they
            // are, and a later stage says what is wrong
            None => {
                while !self.at(TemplateClose) && !self.at(Eof) {
                    if self.at(Dollar) {
                        self.splice();
                    } else if self.at(TemplateOpen) {
                        self.template();
                    } else {
                        self.bump();
                    }
                }
            }
        }
        self.leave_brackets(brackets);
        let closed = (0..)
            .map(|i| self.nth(i))
            .find(|k| matches!(k, TemplateClose | Eof))
            == Some(TemplateClose);
        if !closed {
            self.report(|_| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "this template is not closed",
                    open.span(),
                    "the template opens here",
                )
                .help("close it with a backquote")
            });
        } else if !self.at(TemplateClose) {
            self.expected("the backquote that closes the template");
            self.skip_until(|p| p.at(TemplateClose));
        }
        self.eat(TemplateClose);
        self.close(m, TemplateExpr)
    }

    /// At `$` in a template: `$name` or `$( e )`. The code in the
    /// parentheses is the macro's own, not the template's.
    pub(crate) fn splice(&mut self) -> Closed {
        let m = self.open();
        self.bump();
        if self.at(Ident) {
            // `$x` abbreviates `$(x)`: the name is the same path expression
            let path = self.open();
            let seg = self.open();
            self.bump();
            self.close(seg, PathSeg);
            self.close(path, PathExpr);
        } else if self.at(LParen) {
            let open = self.tok(0);
            self.bump();
            let brackets = self.enter_brackets();
            self.expr();
            self.leave_brackets(brackets);
            if !self.eat(RParen) {
                self.unclosed(open, "the splice");
            }
        } else {
            self.expected("a name or `(` after `$`");
        }
        self.close(m, Splice)
    }
}
