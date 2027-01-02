//! Macros (`macro.fn`, `macro.template`): the item `macro fn`, templates
//! between backquotes and the splices in them.
//!
//! What a template holds is read from the type written where it stands,
//! by the name of that type. A function result or local annotation
//! selects an expression, type, pattern, declaration or sequence.

use crate::Kind::{self, *};
use crate::parser::{Closed, P};
use crate::tree::Node;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FillPosition {
    Expression,
    Statements,
    Members,
}

/// What the code of a template is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    Expr,
    Stmts,
    Type,
    Pat,
    Decl,
    Items,
    Fields,
    Inits,
    Generics,
    Arms,
    Elems,
    Variant,
    Variants,
    Impl,
}

impl Category {
    /// The category a type of `std::macros` names, by its name as written.
    pub fn of_type_name(name: &str) -> Option<Category> {
        match name {
            "Expr" => Some(Category::Expr),
            "Stmts" => Some(Category::Stmts),
            "Type" => Some(Category::Type),
            "Pat" => Some(Category::Pat),
            "Fn" | "Struct" | "Enum" => Some(Category::Decl),
            "Items" => Some(Category::Items),
            "Field" | "Fields" => Some(Category::Fields),
            "Arms" => Some(Category::Arms),
            "Elems" => Some(Category::Elems),
            "Generics" => Some(Category::Generics),
            "Inits" => Some(Category::Inits),
            "Variant" => Some(Category::Variant),
            "Variants" => Some(Category::Variants),
            "Impl" => Some(Category::Impl),
            _ => None,
        }
    }
}

/// The annotation of a simple local supplies the category of a
/// subsequent assignment. Save only changes involving code types.
/// Ordinary functions never allocate a scope table.
#[derive(Default)]
pub(crate) struct Locals<'a> {
    current: crate::hash::FastMap<&'a str, Category>,
    undo: Vec<(&'a str, Option<Category>)>,
}

impl<'a> Locals<'a> {
    pub(crate) fn get(&self, name: &str) -> Option<Category> {
        self.current.get(name).copied()
    }

    pub(crate) fn bind(&mut self, name: &'a str, category: Option<Category>) {
        let old = if let Some(code) = category {
            self.current.insert(name, code)
        } else {
            self.current.remove(name)
        };
        if old != category {
            self.undo.push((name, old));
        }
    }

    pub(crate) fn mark(&self) -> usize {
        self.undo.len()
    }

    pub(crate) fn restore(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (name, previous) = self.undo.pop().unwrap();
            if let Some(code) = previous {
                self.current.insert(name, code);
            } else {
                self.current.remove(name);
            }
        }
    }
}

/// A computed declaration name must be exactly one identifier.
pub fn identifier(name: &str) -> bool {
    let parsed = crate::lex::lex(name);
    matches!(parsed.toks.as_slice(), [tok, _]
        if tok.kind == Ident && tok.start == 0 && tok.end as usize == name.len())
        && parsed.diags.is_empty()
}

/// Whether a `FnItem`-shaped node is a `macro fn`.
pub fn is_macro_item(node: Node<'_>) -> bool {
    node.kind() == MacroItem
}

/// Whether editing the macro body leaves signature collection alone.
/// Only expression macros have an independent body job. In particular
/// a pattern is validated alongside the declarations, so a same-width
/// edit can change even the diagnostics of a file with no callers.
/// Use the written category, also inside `Result<Expr<..>, Error>`.
pub fn has_expression_body(item: Node<'_>, text: &crate::SourceText) -> bool {
    let Some(result) = item.child(Ret) else {
        return false;
    };
    result
        .subtree()
        .filter(|n| n.kind() == Ident)
        .find_map(|n| {
            let span = n.span();
            Category::of_type_name(&text.part(span.start as usize..span.end as usize)?)
        })
        == Some(Category::Expr)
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
        self.function(true);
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

    pub(crate) fn at_trait_result(&self) -> bool {
        self.at_word(0, "Impl") && self.nth(1) == Lt && self.nth(2) == Ident && self.nth(3) == Colon
    }

    /// `Impl<S: X>` uses the shape of a where predicate for the
    /// indexed result (`macro.value.impl`). Keep ordinary type arguments
    /// unchanged, including `Impl<S>` and calls in expression position.
    pub(crate) fn trait_result(&mut self) {
        let result = self.open();
        let ty = self.open();
        let seg = self.open();
        self.bump();
        let args = self.open();
        self.bump();
        let pred = self.open();
        self.ty_no_arrow();
        self.bump();
        self.bounds();
        self.close(pred, WherePred);
        self.expect(Gt, "`>` after the implemented trait");
        self.close(args, GenericArgs);
        self.close(seg, PathSeg);
        self.close(ty, PathType);
        self.close(result, Ret);
    }

    /// The category a written result or local type gives its templates.
    pub(crate) fn written_result(&self) -> Option<Category> {
        self.at(Ident)
            .then(|| Category::of_type_name(self.text_of(0)))
            .flatten()
    }

    /// At the name of a macro in type or pattern position. Keep
    /// chapter 20 forms in their own expression positions.
    pub(crate) fn at_macro_call(&self) -> bool {
        self.nth(1) == Bang && self.nth(2) == LParen && !crate::builtin::is_builtin(self.text_of(0))
    }

    pub(crate) fn macro_call(&mut self) {
        let inner = self.open();
        let kind = self.bang_form();
        self.close(inner, kind);
    }

    pub(crate) fn item_macro(&mut self) {
        let invocation = self.open();
        self.macro_call();
        self.expect_after(Semi, "after a macro use in a module");
        self.close(invocation, MacroInvocation);
    }

    fn quoted_item(&mut self) -> bool {
        if self.at(Dollar) {
            self.splice();
        } else if self.at_item_start() {
            self.item(false);
        } else {
            self.expected("a declaration or splice");
            return false;
        }
        true
    }

    /// At the backquote that opens a template.
    pub(crate) fn template(&mut self) -> Closed {
        let open = self.tok(0);
        let m = self.open();
        self.bump();
        let brackets = self.enter_brackets();
        let quoted = std::mem::replace(&mut self.in_quote, true);
        let mut kind = TemplateExpr;
        match self.macro_result {
            Some(Category::Stmts) => self.statement_template(),
            Some(Category::Type) => self.ty(),
            Some(Category::Pat) => self.pat_top(),
            Some(Category::Decl) => {
                self.quoted_item();
            }
            Some(Category::Arms) => self.match_entries(open, false),
            Some(Category::Elems) => {
                while !self.at_any(&[TemplateClose, Eof]) {
                    if !self.at_expr_start() {
                        self.expected("an element or splice");
                        break;
                    }
                    let before = self.pos;
                    let run = self.element_entry();
                    if self.pos == before {
                        break;
                    }
                    if !self.eat(Comma) && !run && !self.at(TemplateClose) {
                        self.expect_after(Comma, "between elements of the template");
                    }
                }
            }
            Some(
                cat @ (Category::Fields | Category::Inits | Category::Variant | Category::Variants),
            ) => {
                let entry = match cat {
                    Category::Fields => Field,
                    Category::Inits => FieldInit,
                    _ => Variant,
                };
                while !self.at_any(&[TemplateClose, Eof]) {
                    if !self.at_data_entry(entry) {
                        self.expected(if entry == FieldInit {
                            "a field initializer or splice"
                        } else {
                            "a field, variant or splice"
                        });
                        break;
                    }
                    let before = self.pos;
                    let run = self.template_data_entry(entry, cat == Category::Variant);
                    if self.pos == before {
                        break;
                    }
                    if !self.eat(Comma) && !run && !self.at(TemplateClose) {
                        self.expect_after(Comma, "between entries of the template");
                    }
                }
            }
            Some(Category::Generics) => {
                while !self.at_any(&[TemplateClose, Eof]) {
                    if !self.at_generic_entry() {
                        self.expected("a generic parameter or splice");
                        break;
                    }
                    let run = self.generic_entry();
                    if !self.eat(Comma) && !run && !self.at(TemplateClose) {
                        self.expect_after(Comma, "between generic parameters");
                    }
                }
            }
            Some(Category::Items) => {
                while !self.at_any(&[TemplateClose, Eof]) && self.quoted_item() {}
            }
            Some(Category::Impl) if self.at(Impl) => {
                let item = self.open();
                let k = self.implementation();
                self.close(item, k);
            }
            Some(Category::Impl) => {
                self.expected("an implementation");
            }
            Some(Category::Expr) if self.at(Dollar) && self.nth(1) == For => {
                // At the root of an expression quote there is no list
                // to receive the loop's output. Leave nested lists to
                // their own grammar.
                self.report(|p| {
                    crate::diag::Diagnostic::new(
                        crate::codes::EXPECTED,
                        "$for stands only where code repeats",
                        p.tok(0).span(),
                        "this template must produce one expression",
                    )
                });
                self.bump();
                self.expr();
            }
            Some(Category::Expr) if self.at_fill_if() => {
                kind = IfExpr;
                self.fill_if(FillPosition::Expression);
            }
            Some(Category::Expr) if self.at_fill_match() => {
                kind = MatchExpr;
                self.bump();
                self.match_expr(true);
            }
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
        self.in_quote = quoted;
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
        self.close(m, kind)
    }

    fn at_fill_if(&self) -> bool {
        self.at(Dollar) && self.nth(1) == If
    }

    /// A fill standing for one whole expression is the ordinary macro
    /// conditional whose branches yield templates. Keep the delimiters
    /// on the conditional so that no synthetic tokens or spans are needed.
    pub(crate) fn fill_if(&mut self, position: FillPosition) {
        self.bump_n(2);
        self.condition();
        self.fill_branch(position);
        if self.eat(Else) {
            if self.at_fill_if() {
                let other = self.open();
                self.fill_if(position);
                self.close(other, IfExpr);
            } else {
                self.fill_branch(position);
            }
        } else if position == FillPosition::Expression {
            self.report(|p| {
                crate::diag::Diagnostic::new(
                    crate::codes::EXPECTED,
                    "an expression `$if` needs an else branch",
                    p.tok(0).span(),
                    "supply the expression for a false condition here",
                )
            });
        }
    }

    fn at_fill_match(&self) -> bool {
        self.at(Dollar) && self.nth(1) == Match
    }

    pub(crate) fn fill_value(&mut self) {
        let branch = self.open();
        if self.at_fill_if() {
            let statements = std::mem::take(&mut self.statement_fill);
            self.fill_if(if statements {
                FillPosition::Statements
            } else {
                FillPosition::Expression
            });
            self.close(branch, IfExpr);
        } else if self.at_fill_match() {
            self.bump();
            self.match_expr(true);
            self.close(branch, MatchExpr);
        } else {
            self.expr();
            self.close(branch, TemplateExpr);
        }
    }

    fn fill_branch(&mut self, position: FillPosition) {
        let block = self.open();
        if position != FillPosition::Expression {
            let stmt = self.open();
            let branch = self.open();
            if !self.at(LBrace) {
                self.expected("a template branch in braces");
            } else if position == FillPosition::Members {
                self.item_list(false);
            } else {
                self.block();
            }
            self.close(branch, TemplateExpr);
            self.close(stmt, ExprStmt);
            self.close(block, Block);
            return;
        }
        let open = self.tok(0);
        if self.expect(LBrace, "`{` and the expression to place") {
            let ns = self.enter_brackets();
            let stmt = self.open();
            self.fill_value();
            self.close(stmt, ExprStmt);
            if !self.eat(RBrace) {
                self.unclosed(open, "the template branch");
            }
            self.leave_brackets(ns);
        }
        self.close(block, Block);
    }

    /// At `$` in a template: `$name` or `$( e )`. The code in the
    /// parentheses is the macro's own, not the template's.
    pub(crate) fn splice(&mut self) -> Closed {
        let m = self.open();
        // A fill within a larger expression is a splice whose operand
        // is the branch selection. Each arm produces a checked quote.
        if self.in_quote && (self.at_fill_if() || self.at_fill_match()) {
            self.fill_value();
            return self.close(m, Splice);
        }
        self.bump();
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
}
