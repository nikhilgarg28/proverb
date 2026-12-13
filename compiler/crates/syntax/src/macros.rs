//! Macros (`macro.fn`, `macro.template`): the item `macro fn`, templates
//! between backquotes and the splices in them.
//!
//! What a template holds is read from the type written where it stands,
//! by the name of that type. Only the result of a function is read so far:
//! a template in a function, a `macro fn` or one that builds code, whose
//! result is written `Expr<..>` is an expression; one whose result is a
//! declaration value (`Items`, `Struct`, `Enum`, `Decl`, `Impl`,
//! `TraitImpl`) holds declarations (`macro.value.decl`).

use crate::Kind::{self, *};
use crate::parser::{Closed, P};
use crate::tree::Node;

/// What the code of a template is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    Expr,
    /// declarations, as a module or an implementation holds them
    Items,
}

impl Category {
    /// The category a type of `std::macros` names, by its name as written.
    pub fn of_type_name(name: &str) -> Option<Category> {
        match name {
            "Expr" => Some(Category::Expr),
            "Items" | "Struct" | "Enum" | "Decl" | "Impl" | "TraitImpl" => Some(Category::Items),
            _ => None,
        }
    }
}

/// What the place of a splice or filler holds, which says what a filler's
/// bodies hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Among {
    Expr,
    Items,
    Fields,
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
        self.function();
        MacroItem
    }

    /// `derive X using m;` (`macro.derive`): `derive` is a word only here,
    /// before a path (`syntax.lex.contextual`).
    pub(crate) fn at_derive_item(&self) -> bool {
        self.at_word(0, "derive") && matches!(self.nth(1), Ident | ColonColon)
    }

    /// `derive X using m;`: the word, the trait, `using`, the macro. The
    /// caller has opened the node.
    pub(crate) fn derive_item(&mut self) -> Kind {
        let word = self.open();
        self.bump();
        self.close(word, DeriveWord);
        self.ty_no_arrow();
        self.expect(Using, "`using` and the macro that derives the trait");
        self.ty_no_arrow();
        self.expect(Semi, "`;`");
        DeriveItem
    }

    /// At the type after `->` in the signature of a function: the
    /// category its name gives the templates in its body.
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
            Some(Category::Items) => {
                while !self.at(TemplateClose) && !self.at(Eof) {
                    if self.at(Dollar) {
                        self.splice_among(Among::Items);
                    } else if self.at_item_start() {
                        self.item();
                    } else {
                        let before = self.pos;
                        self.not_an_item("a declaration or the backquote that closes the template");
                        if self.pos == before {
                            // a stray closing bracket
                            self.skip();
                        }
                    }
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
            let kind = self.filler(Among::Expr);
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

    /// At `$` where a template repeats declarations or fields: a filler
    /// whose bodies hold more of them, or a splice that places some.
    pub(crate) fn splice_among(&mut self, among: Among) -> Closed {
        if self.at_filler() {
            let m = self.open();
            self.bump();
            let kind = self.filler(among);
            self.close(m, kind)
        } else {
            self.splice()
        }
    }

    /// A filler's body: template code in braces, of what its place holds.
    fn fill_body(&mut self, among: Among, what: &str) {
        match among {
            Among::Expr => self.body(what),
            Among::Items if self.at(LBrace) => {
                self.item_list();
            }
            Among::Fields if self.at(LBrace) => self.fields(),
            Among::Items | Among::Fields => self.expected("`{`"),
        }
    }

    /// After `$`, at `for`, `if` or `match`: a filler. Its header is the
    /// macro's code; each body is template code, in braces, of what the
    /// filler's place holds (`among`).
    fn filler(&mut self, among: Among) -> Kind {
        match self.nth(0) {
            For => {
                self.bump();
                self.pat_top();
                self.expect(In, "`in` and what to fill for");
                self.head_expr();
                self.fill_body(among, "the code to place for each element");
                Fill
            }
            If => {
                self.bump();
                self.condition();
                self.fill_body(among, "the code to place when it holds");
                if self.eat(Else) {
                    if self.at(Dollar) && self.nth(1) == If {
                        let m = self.open();
                        self.bump();
                        let kind = self.filler(among);
                        self.close(m, kind);
                    } else {
                        self.fill_body(among, "the code to place otherwise");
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
