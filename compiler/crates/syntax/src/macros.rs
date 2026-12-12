//! Macros (`macro.fn`, `macro.template`): the item `macro fn`, templates
//! between backquotes and the splices in them.
//!
//! What a template holds is read from the type written where it stands,
//! by the name of that type. Only the result position of a `macro fn` is
//! read so far: a template that is the value of a macro whose result is
//! written `Expr<..>` is an expression.

use crate::Kind::{self, *};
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
        self.macro_signature = true;
        self.function();
        MacroItem
    }

    /// At the type after `->` in the signature of a `macro fn`: the
    /// category its name gives a template in result position.
    pub(crate) fn written_result(&self) -> Option<Category> {
        self.at(Ident)
            .then(|| Category::of_type_name(self.text_of(0)))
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
        if !self.eat(TemplateClose) {
            // the lexer pairs the backquotes and has reported one that is
            // left open; what follows a closed template's code is extra
            if self.unclosed.contains(&open.start) {
                self.skip_until(|p| p.at(Eof));
            } else {
                self.expected("the backquote that closes the template");
                self.skip_until(|p| p.at(TemplateClose));
                self.eat(TemplateClose);
            }
        }
        self.close(m, TemplateExpr)
    }

    /// At `$` in a template: `$name` or `$( e )`. The code in the
    /// parentheses is the macro's own, not the template's. `$for`, `$if`
    /// and `$match` fill code in place (`macro.template.fill`).
    pub(crate) fn splice(&mut self) -> Closed {
        let m = self.open();
        self.bump();
        let adjacent = self.tok_before().end == self.tok(0).start;
        if adjacent && self.at_any(&[For, If, Match]) {
            let kind = self.filler();
            return self.close(m, kind);
        }
        if self.at(Ident) {
            // `$x` abbreviates `$(x)`: the name is the same path expression
            let path = self.open();
            let seg = self.open();
            self.bump();
            self.close(seg, PathSeg);
            self.close(path, PathExpr);
        } else if self.at(LParen) && self.tok_before().end == self.tok(0).start {
            // `$(`, with nothing between: the lexer reads what follows as
            // the macro's own code only then
            let open = self.tok(0);
            self.bump();
            let brackets = self.enter_brackets();
            self.expr();
            self.leave_brackets(brackets);
            if !self.eat(RParen) {
                self.unclosed(open, "the splice");
            }
        } else {
            self.expected("a name or `(` directly after `$`");
        }
        self.close(m, Splice)
    }

    /// After `$`, at `for`, `if` or `match`: a filler. Its header is the
    /// macro's code; each body is template code, in braces.
    fn filler(&mut self) -> Kind {
        match self.nth(0) {
            For => {
                self.bump();
                self.pat_top();
                self.expect(In, "`in` and what to fill for");
                self.head_expr();
                self.body("the code to place for each element");
                Fill
            }
            If => {
                self.bump();
                self.condition();
                self.body("the code to place when it holds");
                if self.eat(Else) {
                    if self.at(Dollar) && self.nth(1) == If {
                        let m = self.open();
                        self.bump();
                        let kind = self.filler();
                        self.close(m, kind);
                    } else {
                        self.body("the code to place otherwise");
                    }
                }
                Fill
            }
            _ => {
                self.bump();
                self.head_expr();
                if self.at(LBrace) {
                    self.match_arms();
                } else {
                    self.expected("`{` and the arms of the `$match`");
                }
                Fill
            }
        }
    }
}
