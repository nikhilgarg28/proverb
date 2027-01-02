//! Declarations: what a file is made of. `GRAMMAR.md` has the grammar.

use crate::codes;
use crate::diag::{Diagnostic, Span};
use crate::kind::Kind::{self, *};
use crate::parser::P;

/// A token that starts a declaration, whatever came before it. Lists that
/// meet one have lost their closing bracket.
pub(crate) const ITEM_START: &[Kind] = &[
    Fn, Struct, Enum, Union, Trait, Impl, Use, Static, Pub, Logic, Trusted, Prop,
];

impl P<'_> {
    pub(crate) fn file(&mut self) {
        let m = self.open();
        self.eat(Shebang);
        self.eat(Frontmatter);
        while !self.at(Eof) {
            if self.at_item_start() {
                self.item(true);
            } else if self.at(Ident) && self.at_macro_call() {
                self.item_macro();
            } else if self.at_any(&[RBrace, RParen, RBracket]) {
                self.stray_closer();
            } else {
                self.not_an_item("a declaration");
            }
        }
        self.close(m, File);
    }

    /// A closing bracket where nothing is open.
    pub(crate) fn stray_closer(&mut self) {
        self.report(|p| {
            Diagnostic::new(
                codes::STRAY_CLOSER,
                format!("this {} closes nothing", p.found()),
                p.tok(0).span(),
                "nothing is open here",
            )
            .fix("remove it", p.tok(0).span(), "")
        });
        self.skip();
    }

    pub(crate) fn at_item_start(&self) -> bool {
        self.at_any(ITEM_START)
            || self.at_any(&[Type, Const, Extern, OldInterface, Import])
            || (self.at(Hash) && self.nth(1) == LBracket)
            || (self.at_word(0, "derive") && self.nth(1) == Impl)
            || (self.at_word(0, "perm") && self.nth(1) == Ident)
            || self.at_macro_item()
            || self.at_derive_item()
            || self.at_open_logic()
            || self.at_spec_mod()
            || self.word_from_rust().is_some()
    }

    /// `open logic`: `open` is a word only before `logic`
    /// (`syntax.lex.contextual`, `logic.fn.open`).
    pub(crate) fn at_open_logic(&self) -> bool {
        self.at_word(0, "open") && self.nth(1) == Logic
    }

    /// `spec mod name`: `spec` is a word only here (`syntax.lex.contextual`).
    fn at_spec_mod(&self) -> bool {
        self.explicit_modules
            && self.at_word(0, "spec")
            && self.at_word(1, "mod")
            && self.nth(2) == Ident
    }

    /// `impl mod name` starts a module's implementation block, not an
    /// implementation for a type (`mod.spec.syntax`).
    fn at_impl_mod(&self) -> bool {
        self.explicit_modules && self.at(Impl) && self.at_word(1, "mod") && self.nth(2) == Ident
    }

    /// The name and the inline body or `;` of a module declaration.
    fn module_rest(&mut self) {
        self.expect(Ident, "the module name");
        if self.at(LBrace) {
            self.item_list(true);
        } else {
            self.expect(Semi, "`;` or a module body");
        }
    }

    /// Something that is not a declaration stands where one must. Report it
    /// once, and pass over everything up to the next declaration.
    fn not_an_item(&mut self, what: &str) {
        self.report(|p| {
            let d = Diagnostic::new(
                codes::EXPECTED,
                format!("expected {what}, found {}", p.found()),
                p.tok(0).span(),
                format!("expected {what}"),
            );
            if p.at_any(&[
                Let, If, While, For, Loop, Match, Return, Using, Prove, OldRewrite,
            ]) {
                d.note("a statement belongs in the body of a function")
            } else {
                d
            }
        });
        let m = self.open();
        let mut depth = 0usize;
        loop {
            match self.nth(0) {
                Eof => break,
                LBrace | LParen | LBracket => depth += 1,
                RBrace | RParen | RBracket if depth == 0 => break,
                RBrace | RParen | RBracket => depth -= 1,
                _ if depth == 0 && self.at_item_start() => break,
                _ => {}
            }
            self.bump();
        }
        self.close(m, Error);
    }

    /// A word that starts a declaration in Rust and is a plain name here.
    fn word_from_rust(&self) -> Option<&'static str> {
        if !self.at(Ident) || !matches!(self.nth(1), Ident | LBrace | Fn | Impl) {
            return None;
        }
        ["mod", "unsafe"]
            .into_iter()
            .find(|w| self.text_of(0) == *w)
    }

    /// Whether a declaration starts here, as a statement of a block.
    pub(crate) fn at_item_in_block(&self) -> bool {
        // `const` and `static` aside, a block's statements start otherwise
        self.at_any(&[
            Fn,
            Trusted,
            Struct,
            Enum,
            Union,
            Trait,
            Impl,
            Use,
            Static,
            Const,
            Pub,
            OldInterface,
            Import,
        ]) || self.at_macro_item()
            || (self.at(Logic) && self.nth(1) == Fn)
            || (self.at_open_logic() && self.nth(2) == Fn)
    }

    /// An explicit-module visibility modifier, shared by declarations and fields.
    fn module_visibility(&mut self) {
        let v = self.open();
        self.bump();
        if self.eat(LParen) {
            if self.eat(In) {
                if self.at_word(0, "crate") || self.at_word(0, "super") || self.at(SelfLower) {
                    self.bump();
                    while self.eat(ColonColon) {
                        self.expect(Ident, "a module in the visibility path");
                    }
                } else {
                    self.expected("`crate`, `self` or `super`");
                }
            } else if self.at_word(0, "crate") || self.at_word(0, "super") || self.at(SelfLower) {
                self.bump();
            } else {
                self.expected("`crate`, `self`, `super` or `in` and an ancestor module path");
            }
            self.expect(RParen, "`)`");
        }
        self.close(v, Vis);
    }

    /// One declaration, with the current token one that starts one.
    pub(crate) fn item(&mut self, module_scope: bool) {
        let m = self.open();
        // where the declaration's derive list is written
        let mut derives: Option<Span> = None;
        while self.at(Hash) && self.nth(1) == LBracket {
            if self.at_word(2, "derive") && self.nth(3) == LParen {
                if derives.is_some() {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "a declaration has one `#[derive(..)]` list",
                            p.tok(0).span(),
                            "a second list",
                        )
                        .help("write its classes and traits in the first list")
                    });
                }
                let start = self.tok(0).span().start;
                derives.get_or_insert(Span::new(start, self.tok(2).span().end));
                self.derive();
            } else {
                self.attr(false);
            }
        }
        let vis = self.at(Pub);
        if vis && self.explicit_modules {
            self.module_visibility();
        } else if vis {
            let v = self.open();
            self.bump();
            if self.at(LParen) {
                self.bump();
                if self.at_word(0, "mod") || self.at_word(0, "pkg") {
                    self.bump();
                } else if self.at_any(&[Ident, SelfLower, In]) && self.nth(1) == RParen {
                    self.report(|p| {
                        let word = p.text_of(0);
                        let d = Diagnostic::new(
                            codes::EXPECTED,
                            format!("`pub({word})` is not a visibility"),
                            p.tok(0).span(),
                            "expected `mod` or `pkg`",
                        )
                        .note("a declaration is visible in its file; `pub(mod)` makes it visible in its module, `pub(pkg)` in its package, and `pub` everywhere");
                        if word == "crate" {
                            d.fix("a package is what Rust calls a crate: write `pkg`", p.tok(0).span(), "pkg")
                        } else {
                            d
                        }
                    });
                    self.bump();
                } else {
                    self.expected("`mod` or `pkg`");
                }
                self.expect(RParen, "`)`");
            }
            self.close(v, Vis);
        }
        // extern qualifies any type declaration; representation eligibility
        // belongs to type checking, not syntax recovery.
        if self.at(Extern)
            && (matches!(self.nth(1), Struct | Enum | Union | Type | Prop)
                || self.at_word(1, "perm"))
        {
            self.bump();
        }
        let kind = match self.nth(0) {
            Use if self.nth(1) == Str => {
                self.old_spelling(
                    "declarations of C code are written in `import c`",
                    "import c",
                );
                self.bump();
                self.foreign_block()
            }
            Use => {
                if vis && !(self.explicit_modules || self.reexports) {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "a `use` is not `pub`: there are no re-exports",
                            p.tok(0).span(),
                            "applies to this file only",
                        )
                        .note("a name has one path, through the module that declares it")
                    });
                }
                self.use_item()
            }
            Import if self.nth(1) == Str => {
                self.report(|p| {
                    let span = p.tok(0).span();
                    Diagnostic::new(
                        codes::OLD_SPELLING,
                        "an `import` names its language",
                        span,
                        "the language belongs after this word",
                    )
                    .fix("write `import c`", span, "import c")
                });
                self.bump();
                self.foreign_block()
            }
            Import if self.nth(1) == Ident && matches!(self.nth(2), Str | LBrace) => {
                if vis {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "an `import` takes no visibility",
                            p.tok(0).span(),
                            "applies to this block",
                        )
                        .help("write `pub` on the declarations inside it")
                    });
                }
                self.bump();
                self.bump();
                self.foreign_block()
            }
            Import => {
                self.old_spelling("an import is written with `use`", "use");
                self.use_item()
            }
            OldInterface => {
                self.old_spelling("a trait is declared with `trait`", "trait");
                self.interface()
            }
            Trusted if self.nth(1) == Struct || self.nth(2) == Struct => {
                self.trusted_note();
                self.structure()
            }
            Const if self.nth(1) == Fn => self.function(false),
            Trusted | Logic | Extern | Fn => self.function(false),
            Struct => self.structure(),
            Enum | Union => self.enumeration(),
            Trait => self.interface(),
            Impl if self.at_impl_mod() => {
                if vis {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "an implementation block takes no visibility",
                            p.tok(0).span(),
                            "the module's visibility is written on its `spec mod`",
                        )
                    });
                }
                self.bump();
                self.bump();
                self.module_rest();
                ImplModItem
            }
            Impl => self.implementation(),
            Type => self.type_item(),
            Const | Static => self.constant(),
            Prop => self.proposition(),
            Ident if self.at_word(0, "derive") && self.nth(1) == Impl => {
                self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "`derive impl` is no longer supported",
                            p.tok(0).span(),
                            "this spelling has been retired",
                        )
                        .help("write an ordinary `impl`, or register a derive macro with `derive Trait using name;`")
                    });
                self.bump();
                self.implementation()
            }
            Ident if self.at_word(0, "perm") && self.nth(1) == Ident => self.proposition(),
            Ident if self.at_macro_item() => {
                if !module_scope || self.in_quote {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            if p.in_quote {
                                "a template cannot declare a macro"
                            } else {
                                "a macro is declared at the top level of a module"
                            },
                            p.tok(0).span(),
                            "move this declaration to module scope",
                        )
                    });
                }
                self.macro_item()
            }
            Ident if self.at_derive_item() => self.derive_item(),
            Ident if self.at_open_logic() => self.function(false),
            Ident if self.explicit_modules && self.at_word(0, "mod") => {
                self.bump();
                self.module_rest();
                ModItem
            }
            Ident if self.at_spec_mod() => {
                self.bump();
                self.bump();
                self.module_rest();
                SpecModItem
            }
            Ident if self.word_from_rust().is_some() => self.rust_word(),
            _ => {
                // attributes or `pub` with no declaration after them
                self.expected("a declaration");
                Error
            }
        };
        if let Some(list) = derives
            && !matches!(kind, StructItem | EnumItem | UnionItem | Error)
        {
            self.report(|_| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "only a struct, an enum or a union takes `#[derive(..)]`",
                    list,
                    "what follows is none of these",
                )
                .help("remove it, or move it to the type")
            });
        }
        self.close(m, kind);
    }

    fn rust_word(&mut self) -> Kind {
        let word = self.word_from_rust().unwrap_or_default();
        let span = self.tok(0).span();
        let d = |msg: &str, label: &str| Diagnostic::new(codes::WORD_FROM_RUST, msg, span, label);
        match word {
            "mod" => {
                self.report(|_| {
                    d("Proverb has no `mod` declaration", "not a keyword here")
                        .note("a module is a directory, and every file in it is part of the module")
                        .help("put the file in a directory of that name, and `use` the module where it is used")
                });
                self.bump();
                self.eat(Ident);
                if self.at(LBrace) {
                    self.item_list(false);
                } else {
                    self.eat(Semi);
                }
                Error
            }
            _ => {
                self.report(|_| {
                    d("Proverb has no `unsafe`", "not a keyword here")
                        .note("every function is checked; what is taken on trust is a declaration marked `trusted`, in an `import` of a C header")
                        .fix("remove it", span, "")
                });
                self.bump();
                Error
            }
        }
    }

    pub(crate) fn at_attribute(&self) -> bool {
        self.at(Hash) && self.nth(1) == LBracket
    }

    pub(crate) fn attributes(&mut self) {
        while self.at_attribute() {
            self.attr(false);
        }
    }

    pub(crate) fn attribute_precedes_item(&self) -> bool {
        let mut offset = 0;
        while self.nth(offset) == Hash && self.nth(offset + 1) == LBracket {
            offset += 2;
            let mut depth = 1;
            while depth > 0 {
                match self.nth(offset) {
                    LBracket => depth += 1,
                    RBracket => depth -= 1,
                    Eof => return true,
                    _ => {}
                }
                offset += 1;
            }
        }
        offset != 0
            && (ITEM_START.contains(&self.nth(offset))
                || matches!(
                    self.nth(offset),
                    Type | Const | Extern | OldInterface | Import
                ))
    }

    /// `#[...]`: its contents are kept as tokens, but for the measure of
    /// `#[decreases(e)]`, for `#[decidable(p)]`, for the alignment of
    /// `#[repr(align(e))]`, and for the value of a named field attribute.
    fn attr(&mut self, field: bool) {
        let m = self.open();
        self.bump();
        let open = self.tok(0);
        self.bump();
        // The executable test of a proof field (`bytes.class.derive`).
        if self.at_word(0, "check") {
            let check = self.open();
            self.bump();
            self.expect(LParen, "`(` before the field test");
            self.expr();
            self.expect(RParen, "`)`");
            self.close(check, FieldCheck);
            self.expect(RBracket, "`]` after the field test");
            self.close(m, Attr);
            return;
        }
        // Field metadata is an expression. Preserve the separate token
        // grammars of the library annotations on declarations.
        if field && self.at_word(0, "attr") && self.nth(1) == LParen {
            self.bump_n(2);
            self.expr();
            self.expect(RParen, "`)`");
        }
        // `#[decreases(e)]`: the measure is an expression of the function's
        // parameters (logic.fn.total), so it is parsed as one.
        if self.at_word(0, "decreases") && self.nth(1) == LParen {
            self.bump();
            self.bump();
            self.expr();
            self.expect(RParen, "`)`");
        }
        // `#[decidable(p)]`: `p` names a function (logic.decide.fn.proof).
        if self.at_word(0, "decidable") {
            let decidable = self.open();
            self.bump();
            if self.eat(LParen) {
                self.expr();
                self.expect(RParen, "`)`");
            }
            self.close(decidable, Decidable);
        }
        // `#[repr(align(e))]`: a const argument, an expression of the
        // struct's const parameters (layout.repr.align)
        let align_at = if self.at_word(2, "C") && self.nth(3) == Comma {
            4
        } else {
            2
        };
        if self.at_word(0, "repr")
            && self.nth(1) == LParen
            && self.at_word(align_at, "align")
            && self.nth(align_at + 1) == LParen
        {
            for _ in 0..align_at {
                self.bump();
            }
            let align = self.open();
            self.bump();
            self.bump();
            self.expr();
            self.expect(RParen, "`)`");
            self.close(align, ReprAlign);
        }
        let mut depth = 1;
        while depth > 0 {
            match self.nth(0) {
                LBracket => depth += 1,
                RBracket => depth -= 1,
                Eof => {
                    self.unclosed(open, "the attribute");
                    break;
                }
                _ => {}
            }
            self.bump();
        }
        self.close(m, Attr);
    }

    /// A word Proverb once used, where the word it uses now belongs.
    fn old_spelling(&mut self, msg: &str, now: &'static str) {
        self.report(|p| {
            let span = p.tok(0).span();
            Diagnostic::new(codes::OLD_SPELLING, msg, span, "not written so").fix(
                format!("write `{now}`"),
                span,
                now,
            )
        });
    }

    /// `#[derive(A, !B)]`: the classes and derived traits of a declaration.
    /// It is the declaration's `Bounds`, which is where a class is read.
    fn derive(&mut self) {
        let m = self.open();
        self.bump(); // #
        let open = self.tok(0);
        self.bump(); // [
        self.bump(); // derive
        self.bump(); // (
        self.derive_list();
        if !self.eat(RBracket) {
            self.unclosed(open, "the attribute");
        }
        self.close(m, Bounds);
    }

    /// `A, !B, Model(derive(C)))`: the derives of a list and its `)`; the
    /// `(` has been taken. A derive named by a path may take arguments
    /// (`gen.derive.args`), so a `(` after its name starts them rather
    /// than indices.
    fn derive_list(&mut self) {
        while !self.at_any(&[RParen, RBracket, Eof]) {
            let b = self.open();
            self.eat(Bang);
            if self.at_any(&[Ident, SelfUpper]) || self.anchored_type() {
                let t = self.open();
                self.path_type_here(false);
                self.close(t, PathType);
                if self.at(LParen) {
                    self.derive_args();
                }
            } else {
                self.ty_no_arrow();
            }
            self.close(b, Bound);
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RParen, "`)`");
    }

    /// A named option takes an expression. A nested derive takes a list.
    fn derive_args(&mut self) {
        let m = self.open();
        self.bump(); // (
        while self.at_expr_start() {
            let a = self.open();
            if self.at(Ident) && matches!(self.nth(1), Eq | LParen | RParen | Comma) {
                self.bump();
                if self.eat(Eq) {
                    self.expr();
                } else if self.at(LParen) {
                    self.bump();
                    self.derive_list();
                }
            } else {
                // Preserve positional expressions for a diagnostic at the argument.
                self.expr();
            }
            self.close(a, DeriveArg);
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RParen, "`)`");
        self.close(m, DeriveArgs);
    }

    /// The source and the items of an `import` (`mod.import`), after its
    /// language: what the source declares, as this program is to see it.
    fn foreign_block(&mut self) -> Kind {
        self.expect(Str, "a header in quotes");
        if self.at(LBrace) {
            self.item_list(false);
        } else {
            self.expected("`{` and the declarations taken from the header");
        }
        ForeignBlock
    }

    fn use_item(&mut self) -> Kind {
        self.bump();
        if self.explicit_modules {
            self.use_tree(0, false);
            self.expect_after(Semi, "after a `use`");
            return UseItem;
        }
        self.expect(Ident, "the name of a module");
        while self.at(ColonColon) {
            self.bump();
            if self.at(LBrace) {
                self.list(
                    RBrace,
                    ImportList,
                    "the names imported",
                    |p| p.at(Ident),
                    |p| {
                        p.bump();
                        if p.eat(As) {
                            p.expect(Ident, "the name to import it as");
                        }
                    },
                );
                break;
            }
            if !self.expect(Ident, "a name") {
                break;
            }
        }
        if self.eat(As) {
            self.expect(Ident, "the name to import it as");
        }
        self.expect_after(Semi, "after a `use`");
        UseItem
    }

    fn use_tree(&mut self, depth: usize, has_parent: bool) {
        let m = self.open();
        if depth >= 128 {
            self.expected("a use tree nested fewer than 128 levels deep");
            self.skip_until(|p| p.at_any(&[Comma, Semi, RBrace]));
            self.close(m, Error);
            return;
        }
        if self.at(ColonColon) && has_parent {
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "`::` can anchor an import only at the start of its path",
                    p.tok(0).span(),
                    "a dependency anchor after an existing path",
                )
            });
        }
        let mut has_prefix = has_parent || self.at(ColonColon);
        self.eat(ColonColon);
        while self.at_any(&[Ident, SelfLower]) {
            has_prefix = true;
            self.bump();
            if !self.eat(ColonColon) {
                if self.eat(As) && !self.eat(Underscore) {
                    self.expect(Ident, "an import alias or `_`");
                }
                self.close(m, UseTree);
                return;
            }
        }
        if self.at(LBrace) {
            self.list(
                RBrace,
                ImportList,
                "the names imported",
                |p| p.at_any(&[Ident, SelfLower, ColonColon, LBrace, Star]),
                |p| p.use_tree(depth + 1, has_prefix),
            );
            if self.at(As) {
                let invalid = self.open();
                self.report(|p| {
                    Diagnostic::new(
                        codes::EXPECTED,
                        "an alias after an import list is not allowed",
                        p.tok(0).span(),
                        "rename a single entry instead",
                    )
                });
                self.bump();
                self.eat(Ident);
                self.close(invalid, Error);
            }
        } else if !self.eat(Star) {
            self.expected("a name, `*` or a list of imports");
        }
        self.close(m, UseTree);
    }

    /// `{ declarations }`, with the current token the `{`.
    pub(crate) fn item_list(&mut self, module_items: bool) -> Kind {
        let m = self.open();
        let open = self.tok(0);
        self.bump();
        loop {
            if self.eat(RBrace) {
                break;
            }
            if self.at(Eof) {
                self.unclosed(open, "the declarations");
                break;
            }
            if self.at_item_start() {
                self.item(module_items);
            } else if module_items && self.at(Ident) && self.at_macro_call() {
                self.item_macro();
            } else if self.at(Dollar) && self.nth(1) == For {
                // As with a statement fill, only the head runs when
                // building the template. Its body holds declarations.
                let hole = self.open();
                let fill = self.open();
                self.bump_n(2);
                self.pat_top();
                self.expect(In, "`in` and what to go through");
                self.head_expr();
                let branch = self.open();
                if self.at(LBrace) {
                    self.item_list(false);
                } else {
                    self.expected("the declarations to repeat in braces");
                }
                self.close(branch, TemplateExpr);
                self.close(fill, ForExpr);
                self.close(hole, Splice);
            } else if !module_items
                && self.macro_result.is_some()
                && self.at(Dollar)
                && self.nth(1) == If
            {
                let hole = self.open();
                let fill = self.open();
                self.fill_if(crate::macros::FillPosition::Members);
                self.close(fill, IfExpr);
                self.close(hole, Splice);
            } else if !module_items && self.macro_result.is_some() && self.at(Dollar) {
                self.splice();
            } else if self.at(DotDot) {
                // `..` stands for declarations that do not matter here
                let e = self.open();
                self.bump();
                self.close(e, Elided);
            } else if self.at_any(&[RParen, RBracket]) {
                self.stray_closer();
            } else {
                self.not_an_item("a declaration or `}`");
            }
        }
        self.close(m, ItemList);
        ItemList
    }

    /// `trusted "reason"`, before a function or a struct of an `import`.
    fn trusted_note(&mut self) {
        let m = self.open();
        self.bump();
        self.expect(Str, "a string saying what is being trusted");
        self.close(m, TrustedNote);
    }

    pub(crate) fn function(&mut self, entry: bool) -> Kind {
        // a template is read by the result this function writes; a
        // function inside it starts over
        let outer = self.macro_result.take();
        let locals = std::mem::take(&mut self.macro_locals);
        let kind = self.function_parts(entry);
        self.macro_locals = locals;
        self.macro_result = outer;
        kind
    }

    fn function_parts(&mut self, entry: bool) -> Kind {
        if self.at(Trusted) {
            self.trusted_note();
        }
        let trouble = self.trouble;
        if self.at_open_logic() {
            let m = self.open();
            self.bump();
            self.close(m, OpenMark);
        }
        if !self.eat(Const) && !self.eat(Logic) {
            self.eat(Extern);
        }
        if !self.expect(Fn, "`fn`") {
            return Error;
        }
        if self.at(Dollar) {
            self.splice();
        } else {
            self.expect(Ident, "the name of the function");
        }
        // The lexer emits Dollar only directly inside a template.
        if !entry && self.at(Dollar) {
            // A whole signature occupies the parameter position. Nest it
            // so name splices remain direct children of the declaration.
            // The ordinary parameter walk resolves the source handle.
            let signature = self.open();
            self.splice();
            self.close(signature, Params);
            if !self.at(LBrace) {
                self.expected("the body after a complete signature splice");
            } else {
                // No written result selects the category here. The block
                // still contains the enclosing template's statement fills.
                self.macro_result = Some(crate::macros::Category::Stmts);
                self.block();
            }
            return FnItem;
        }
        if self.at(Lt) {
            self.generics();
        }
        // A helper can receive the subject of an indexed Impl too.
        // Its parameter types are resolved during declaration checking.
        let has_input = self.at(LParen) && self.nth(1) != RParen;
        if self.at(LParen) {
            self.function_params(RParen, entry);
        } else {
            self.expected("`(` and the function's parameters");
        }
        if self.eat(Arrow) {
            // a written result of a code type gives the templates in the
            // body their category, in a `macro fn` or in a function that
            // builds code (`macro.fn`)
            self.macro_result = self.written_result();
            if (entry || has_input) && self.at_trait_result() {
                self.trait_result();
            } else {
                self.ret();
            }
        }
        loop {
            if self.at(Where) {
                self.where_clause();
            } else if self.explicit_modules
                && self.at_attribute()
                && (self.at_word(2, "cfg") || self.at_word(2, "cfg_attr"))
            {
                let saved = self.save();
                let start = self.tok(0).start;
                self.attributes();
                if !self.at_word(0, "needs") && !self.at_word(0, "gives") {
                    self.restore(saved);
                    break;
                }
                let span = Span::new(start, self.prev_end());
                self.report(|_| {
                    Diagnostic::new(
                        codes::BAD_CONFIGURATION,
                        "cfg is not allowed on a contract clause",
                        span,
                        "this configuration attribute gates a contract clause",
                    )
                    .help(
                        "Put the attribute on the function and check its whole signature together.",
                    )
                });
                self.contract();
            } else if self.at_contract("needs") || self.at_contract("gives") {
                self.contract();
            } else {
                break;
            }
        }
        if self.trouble > trouble {
            // the signature is broken; find the body
            self.skip_until(|p| p.at(LBrace) || p.at(Semi) || p.at_item_start());
        }
        if self.at(LBrace) {
            self.block();
        } else if !self.eat(Semi) {
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    format!("expected the function's body or `;`, found {}", p.found()),
                    Span::at(p.prev_end()),
                    "the body, or `;`, belongs here",
                )
                .note("a function with no body, as in a trait, ends with `;`")
            });
        }
        FnItem
    }

    /// The result of a function: a type, or named results `(r: T, ..)`.
    fn ret(&mut self) {
        let m = self.open();
        if self.at(LParen) && self.nth(1) == Ident && self.nth(2) == Colon {
            self.list(
                RParen,
                NamedRet,
                "the results",
                P::at_tuple_component,
                |p| {
                    // a part may be left unnamed after the first, as in
                    // any tuple type (`syntax.type.tuple.dependent`)
                    let m = p.open();
                    if p.at(Ident) && p.nth(1) == Colon {
                        p.bump();
                        p.bump();
                    }
                    p.ty();
                    p.close(m, Param);
                },
            );
        } else {
            self.result_ty();
        }
        self.close(m, Ret);
    }

    /// Whether `word(` stands here, `word` being `needs` or `gives`.
    pub(crate) fn at_contract(&self, word: &str) -> bool {
        self.nth(1) == LParen && self.at_word(0, word)
    }

    /// `needs(..)` or `gives(..)`, with the current token the word.
    pub(crate) fn contract(&mut self) {
        let m = self.open();
        let kind = if self.at_word(0, "needs") {
            Needs
        } else {
            Gives
        };
        self.bump();
        self.list_here(
            RParen,
            "what the function needs or gives",
            P::at_contract_item,
            |p| {
                if p.at(DotDot) {
                    let m = p.open();
                    p.bump();
                    p.close(m, Elided);
                    return;
                }
                let m = p.open();
                // `mut own: Alive(k)`: an entry its body may lend by `&mut`
                if p.at(Mut) && p.nth(1) == Ident && p.nth(2) == Colon {
                    p.bump();
                }
                if p.at(Ident) && p.nth(1) == Colon {
                    p.bump();
                    p.bump();
                }
                p.ty();
                if p.at(If) {
                    p.report(|p| {
                        Diagnostic::new(
                            codes::OLD_SPELLING,
                            "an entry has no condition",
                            p.tok(0).span(),
                            "not written so",
                        )
                        .help(
                            "return an `Option` to hand something back only sometimes, and put a \
                             proof's condition in its proposition: `@(c ==> P)`",
                        )
                    });
                    p.skip_until(|p| p.at(Comma));
                }
                p.close(m, ContractItem);
            },
        );
        self.close(m, kind);
    }

    fn at_contract_item(&self) -> bool {
        self.at(DotDot) || self.at_type_start() || (self.at(Mut) && self.nth(1) == Ident)
    }

    /// `(` parameters `)`, or between bars for a closure's type.
    pub(crate) fn params(&mut self, close: Kind) {
        self.function_params(close, false);
    }

    // Only macro entry points have a positional pack (macro.use.variadic).
    // The type of a following parameter determines whether it is options.
    fn function_params(&mut self, close: Kind, entry: bool) {
        // The lexer emits Dollar only inside a quote. A receiver
        // handle binds a value even when it has no written type.
        let quoted = !entry && close == RParen;
        self.list(
            close,
            Params,
            "the parameters",
            |p| p.at_any(&[Ident, SelfLower, Amp, Mut]) || (quoted && p.at(Dollar)) || (entry && p.at(DotDot)) || p.at_attribute(),
            |p| {
                let m = p.open();
                p.attributes();
                if p.at(Amp) {
                    p.bump();
                    p.eat(Mut);
                    if quoted && p.at(Dollar) {
                        p.splice();
                    } else {
                        p.expect(SelfLower, "`self`");
                    }
                    p.close(m, SelfParam);
                    return;
                }
                if p.at(SelfLower) {
                    p.bump();
                    if p.eat(Colon) {
                        p.ty();
                    }
                    p.close(m, SelfParam);
                    return;
                }
                if !entry || !p.eat(DotDot) {
                    p.eat(Mut);
                }
                if quoted && p.at(Dollar) {
                    p.splice();
                    if !p.at(Colon) {
                        p.close(m, SelfParam);
                        return;
                    }
                } else {
                    p.expect(Ident, "the name of the parameter");
                }
                p.expect(Colon, "`:` and the parameter's type");
                p.ty();
                if p.at(Eq) {
                    // `gen.param.default`: only a generic parameter has a default
                    let e = p.open();
                    p.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "a parameter takes no default; only a generic parameter does",
                            p.tok(0).span(),
                            "a default here",
                        )
                        .help("declare it among the generic parameters, as in `fn read<f: Frac = 1>(..)`")
                    });
                    p.bump();
                    if p.at_expr_start() {
                        p.expr();
                    }
                    p.close(e, Error);
                }
                p.close(m, Param);
            },
        );
    }

    pub(crate) fn generics(&mut self) {
        let m = self.open();
        self.list_entries(
            Gt,
            "the generic parameters",
            Self::at_generic_entry,
            Self::generic_entry,
        );
        self.close(m, Generics);
    }

    pub(crate) fn at_generic_entry(&self) -> bool {
        self.at_any(&[Ident, Const]) || self.at_attribute() || (self.in_quote && self.at(Dollar))
    }

    /// An entire sequence owns its separators. A spliced name with
    /// bounds or a default introduces one parameter.
    pub(crate) fn generic_entry(&mut self) -> bool {
        let m = if self.in_quote && self.at(Dollar) {
            let name = self.splice();
            if !self.at_any(&[Colon, Eq]) {
                return true;
            }
            self.open_before(name)
        } else {
            let m = self.open();
            self.attributes();
            if self.eat(Const) {
                self.expect(Ident, "the name of the constant parameter");
                self.expect(Colon, "`:` and the parameter's type");
                self.ty();
                self.generic_default();
                self.close(m, ConstParam);
                return false;
            }
            self.expect(Ident, "the generic parameter's name");
            m
        };
        if self.eat(Colon) {
            self.bounds();
        }
        self.generic_default();
        self.close(m, GenericParam);
        false
    }

    /// `= default` after a generic parameter (`gen.param.default`).
    fn generic_default(&mut self) {
        if self.eat(Eq) {
            if self.at_generic_arg() {
                self.generic_arg();
            } else {
                self.expected("the parameter's default: a type, a literal or a block");
            }
        }
    }

    /// `A + ?B`
    pub(crate) fn bounds(&mut self) {
        let m = self.open();
        loop {
            self.bound();
            if !self.eat(Plus) {
                break;
            }
        }
        self.close(m, Bounds);
    }

    /// One bound: `A` or `?A`.
    pub(crate) fn bound(&mut self) {
        let b = self.open();
        if self.at(Bang) {
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "a bound cannot require the absence of a trait",
                    p.tok(0).span(),
                    "remove `!` for a required trait, or use `?Discard` to allow linear values",
                )
            });
            self.bump();
        } else {
            self.eat(Question);
        }
        // the trait of a bound may fix its associated types
        self.bound_args = self.at_any(&[Ident, SelfUpper, ColonColon]);
        self.ty_no_arrow();
        self.bound_args = false;
        self.close(b, Bound);
    }

    fn where_clause(&mut self) {
        let m = self.open();
        self.bump();
        loop {
            let w = self.open();
            self.ty_no_arrow();
            self.expect(Colon, "`:` and what the type must implement");
            self.bounds();
            self.close(w, WherePred);
            if !self.eat(Comma) || !self.at_type_start() {
                break;
            }
        }
        self.close(m, WhereClause);
    }

    /// What follows the name of a struct, enum, union or trait, up to
    /// its body: generic parameters, logical indices, bounds, `where`.
    /// Returns whether it read the fields of a tuple struct.
    fn header(&mut self, what: &str, indices: bool) -> bool {
        let mut tuple = false;
        let class = !self.at(Trait) && !self.at(OldInterface);
        let keyword = self.tok(0);
        self.bump();
        if self.at(Dollar) && matches!(keyword.kind, Struct | Enum) {
            self.splice();
        } else {
            self.expect(Ident, what);
        }
        if self.at(Lt) {
            self.generics();
        }
        if indices && self.at(LParen) && keyword.kind == Struct && !self.at_indexed_list() {
            self.tuple_fields();
            tuple = true;
        } else if indices && self.at(LParen) {
            if keyword.kind == Struct {
                // `struct Name(index: T) { .. }` was the spelling of a
                // permission record. It is still parsed, for one error.
                self.report(|_| {
                    let span = keyword.span();
                    Diagnostic::new(
                        codes::OLD_SPELLING,
                        "a struct's indices are written among its generic parameters",
                        span,
                        "not written so",
                    )
                    .help("write `struct Name<index: T> { .. }`")
                });
            }
            self.params(RParen);
        }
        if self.at(Colon) {
            if class {
                self.report(|p| {
                    let bang = if p.nth(1) == Bang { "!" } else { "" };
                    let at = if bang.is_empty() { 1 } else { 2 };
                    let form = if p.nth(at) == Ident {
                        format!("#[derive({bang}{})]", p.text_of(at))
                    } else {
                        "#[derive(..)]".to_string()
                    };
                    Diagnostic::new(
                        codes::OLD_SPELLING,
                        format!("a class is written `{form}` before the declaration"),
                        p.tok(0).span(),
                        "not written after a colon",
                    )
                });
            }
            self.bump();
            if class {
                // The obsolete class spelling above has its own diagnostic.
                self.eat(Bang);
            }
            self.bounds();
        }
        if self.at(Where) {
            self.where_clause();
        }
        tuple
    }

    fn structure(&mut self) -> Kind {
        let tuple = self.header("the name of the struct", true);
        if tuple && self.at(LBrace) {
            // `types.struct.tuple`: positional fields, or named ones, not both
            let m = self.open();
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "a tuple struct has no body in braces",
                    p.tok(0).span(),
                    "a body after the positional fields",
                )
                .help("end the declaration with `;`, or give every field a name in braces and no list")
            });
            self.fields();
            self.close(m, Error);
        } else if self.at(LBrace) {
            self.fields();
        } else if tuple {
            self.expect_after(Semi, "after the tuple struct's fields");
        } else if !self.eat(Semi) {
            self.expected("`{` and the struct's fields, or `;`");
        }
        StructItem
    }

    /// Whether the `(` here opens a list with an entry `name: T`: the
    /// indices of a permission record, not the fields of a tuple struct.
    fn at_indexed_list(&self) -> bool {
        let mut depth = 0usize;
        let mut k = 0;
        let mut prev = Eof;
        loop {
            let here = self.nth(k);
            match here {
                LParen | LBracket | LBrace | Lt => depth += 1,
                RParen | RBracket | RBrace | Gt => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return false;
                    }
                }
                Eof | Semi => return false,
                Ident
                    if depth == 1 && matches!(prev, LParen | Comma) && self.nth(k + 1) == Colon =>
                {
                    return true;
                }
                _ => {}
            }
            prev = here;
            k += 1;
        }
    }

    /// `(V T, ..)`: the fields of a tuple struct (`types.struct.tuple`).
    fn tuple_fields(&mut self) {
        let open = self.tok(0);
        let m = self.open();
        let mut count = 0;
        self.list_here(
            RParen,
            "the fields",
            |p| p.at(Pub) || p.at_type_start() || p.at_attribute(),
            |p| {
                count += 1;
                let f = p.open();
                p.attributes();
                p.field_visibility();
                p.ty();
                p.close(f, TupleField);
            },
        );
        if count == 0 && self.tok_before().kind == RParen {
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "a struct with no fields is written `struct Name {}`",
                    Span::new(open.start, p.tok_before().end),
                    "an empty list of fields",
                )
            });
        }
        self.close(m, TupleFieldList);
    }

    fn field_visibility(&mut self) {
        if self.at(Pub) && self.explicit_modules {
            self.module_visibility();
        } else if self.at(Pub) {
            let v = self.open();
            self.bump();
            if self.eat(LParen) {
                self.eat(Ident);
                self.expect(RParen, "`)`");
            }
            self.close(v, Vis);
        }
    }

    /// `{ name: Type, .. }`: the fields of a struct or of a permission record.
    fn fields(&mut self) {
        self.data_list(Field);
    }

    fn enumeration(&mut self) -> Kind {
        let kind = if self.at(Enum) { EnumItem } else { UnionItem };
        let _ = self.header("the name of the type", false);
        if self.at(LBrace) {
            self.data_list(Variant);
        } else {
            self.expected("`{` and the variants");
        }
        kind
    }

    pub(crate) fn data_list(&mut self, entry: Kind) {
        if entry == FieldInit {
            // Initializers are direct children of the struct expression.
            self.list_entries(
                RBrace,
                "the fields",
                |p| p.at_data_entry(FieldInit),
                |p| p.data_entry(FieldInit),
            );
            return;
        }
        let m = self.open();
        let (what, list) = if entry == Field {
            ("the fields", FieldList)
        } else {
            ("the variants", VariantList)
        };
        self.list_entries(
            RBrace,
            what,
            |p| p.at_data_entry(entry),
            |p| p.data_entry(entry),
        );
        self.close(m, list);
    }

    pub(crate) fn at_data_entry(&self, entry: Kind) -> bool {
        if entry == FieldInit {
            return self.at(Ident) || self.at_attribute() || (self.in_quote && self.at(Dollar));
        }
        self.at(Ident)
            || (self.at(Dollar) && self.macro_result.is_some())
            || if entry == Field {
                self.at_any(&[Pub, DotDot]) || (self.at(Hash) && self.nth(1) == LBracket)
            } else {
                self.at_attribute()
            }
    }

    fn repeat_entries(&mut self, body: impl FnOnce(&mut Self)) {
        let hole = self.open();
        let fill = self.open();
        self.bump_n(2);
        self.pat_top();
        self.expect(In, "`in` and what to go through");
        self.head_expr();
        let branch = self.open();
        if self.at(LBrace) {
            body(self);
        } else {
            self.expected("the entries to repeat in braces");
        }
        self.close(branch, TemplateExpr);
        self.close(fill, ForExpr);
        self.close(hole, Splice);
    }

    /// Returns true for a sequence that owns its separators.
    pub(crate) fn element_entry(&mut self) -> bool {
        if self.in_quote && self.at(Dollar) && self.nth(1) == For {
            self.repeat_entries(|p| {
                p.list_entries(RBrace, "the elements", P::at_expr_start, P::element_entry)
            });
            true
        } else {
            self.expr();
            false
        }
    }

    fn data_entry(&mut self, entry: Kind) -> bool {
        self.template_data_entry(entry, false)
    }

    pub(crate) fn template_data_entry(&mut self, entry: Kind, single_variant: bool) -> bool {
        let m = if self.at(Dollar) && self.nth(1) == For {
            self.repeat_entries(|p| p.data_list(entry));
            return true;
        } else if entry == FieldInit {
            let init = self.open();
            self.attributes();
            let hole = self.in_quote && self.at(Dollar);
            if hole {
                self.splice();
            } else {
                self.expect(Ident, "the field name");
            }
            let value = self.eat(Colon);
            if value {
                self.expr();
            }
            self.close(init, FieldInit);
            // `$f: value` is a single initializer. Only a sequence splice
            // can supply the separator before the next entry.
            return hole && !value;
        } else if self.at(Dollar) {
            let name = self.splice();
            // In a singular Variant quotation the comma ends a unit
            // constructor name. A bare splice still forwards a fragment.
            let unit_name = single_variant && self.at(Comma);
            if !unit_name && !self.at(if entry == Field { Colon } else { LParen }) {
                return true;
            }
            self.open_before(name)
        } else {
            let m = self.open();
            if entry == Field {
                if self.eat(DotDot) {
                    self.close(m, Elided);
                    return false;
                }
                while self.at(Hash) {
                    self.attr(true);
                }
                self.field_visibility();
            } else {
                self.attributes();
            }
            if self.at(Dollar) && self.macro_result.is_some() {
                self.splice();
            } else {
                self.expect(
                    Ident,
                    if entry == Field {
                        "the name of the field"
                    } else {
                        "the variant name"
                    },
                );
            }
            m
        };
        if entry == Field {
            self.expect(Colon, "`:` and the field's type");
            self.ty();
        } else if self.at(LParen) {
            self.list(
                RParen,
                TupleType,
                "the variant's contents",
                P::at_type_element,
                P::type_element,
            );
        }
        if entry == Variant && self.eat(Eq) {
            self.eat(Minus);
            self.expect(Int, "the integer tag");
        }
        self.close(m, entry);
        false
    }

    fn interface(&mut self) -> Kind {
        let _ = self.header("the name of the trait", false);
        if self.at(LBrace) {
            self.item_list(false);
        } else {
            self.expected("`{` and the trait's functions");
        }
        TraitItem
    }

    pub(crate) fn implementation(&mut self) -> Kind {
        self.bump();
        if self.at(Lt) {
            self.generics();
        }
        self.ty_no_arrow();
        if self.eat(For) {
            self.ty_no_arrow();
        }
        if self.at(Where) {
            self.where_clause();
        }
        if self.at(LBrace) {
            self.item_list(false);
        } else {
            self.expected("`{` and the functions implemented");
        }
        ImplItem
    }

    /// `type A<T> = U;`, or in a trait `type A: Bound;`.
    fn type_item(&mut self) -> Kind {
        self.bump();
        self.expect(Ident, "the name of the type");
        if self.at(Lt) {
            self.generics();
        }
        if self.eat(Colon) {
            self.bounds();
        }
        if self.eat(Eq) {
            self.ty();
        }
        self.expect_after(Semi, "after a type declaration");
        TypeItem
    }

    fn constant(&mut self) -> Kind {
        let kind = if self.at(Const) {
            ConstItem
        } else {
            StaticItem
        };
        self.bump();
        if kind == StaticItem {
            self.eat(Mut);
        }
        self.expect(Ident, "the name of the constant");
        if self.expect(Colon, "`:` and the type") {
            self.ty();
        }
        if self.expect(Eq, "`=` and the value") {
            self.expr();
        }
        self.expect_after(Semi, "after a constant");
        kind
    }

    /// `prop P(params) { Ctor(params) => { .. } .. }`, `perm K(params);` or
    /// `perm K(params) { fields }`. The last is a permission record: a
    /// logical struct with indices, and a `StructItem` in the tree.
    fn proposition(&mut self) -> Kind {
        let kind = if self.at(Prop) { PropItem } else { PermItem };
        if kind == PermItem {
            // `perm` declarations are gone (RFC 0080 D12); the old form is
            // still parsed, for one error
            self.report(|p| {
                let span = p.tok(0).span();
                Diagnostic::new(
                    codes::OLD_SPELLING,
                    "a permission is a struct, not a `perm` declaration",
                    span,
                    "not written so",
                )
                .help(
                    "declare `#[derive(Phantom)] struct Name<..> { _seal: () }`, with its indices \
                     among its generic parameters and a private field to seal it",
                )
            });
        }
        if kind == PermItem && self.at_perm_record() {
            // The word is a node of its own, so that the name is the
            // declaration's first identifier, as it is in a struct.
            let word = self.open();
            self.bump();
            self.close(word, PermWord);
            self.expect(Ident, "the name");
            if self.at(Lt) {
                self.generics();
            }
            self.params(RParen);
            self.fields();
            return StructItem;
        }
        self.bump();
        self.expect(Ident, "the name");
        if self.at(Lt) {
            self.generics();
        }
        if self.at(LParen) {
            self.params(RParen);
        }
        if kind == PropItem && self.at(LBrace) {
            let open = self.tok(0);
            self.bump();
            loop {
                if self.eat(RBrace) {
                    break;
                }
                if !self.at(Ident) {
                    if self.at(Eof) || self.at_any(ITEM_START) {
                        self.unclosed(open, "the proposition");
                    } else {
                        self.expected("a way to prove the proposition, as `Name(..) => { .. }`");
                        self.skip();
                        continue;
                    }
                    break;
                }
                let m = self.open();
                self.bump();
                if self.at(LParen) {
                    self.params(RParen);
                }
                self.expect(FatArrow, "`=>` and what must hold");
                if self.at(LBrace) {
                    self.block();
                } else {
                    self.expected("`{` and what must hold");
                }
                self.eat(Comma);
                self.close(m, PropCtor);
            }
        } else {
            self.expect_after(Semi, "after the declaration");
        }
        kind
    }

    /// Whether the `perm` here declares a record: indices, then `{`.
    fn at_perm_record(&mut self) -> bool {
        let state = self.save();
        self.bump();
        self.eat(Ident);
        if self.at(Lt) {
            self.generics();
        }
        let record = self.at(LParen) && {
            self.params(RParen);
            self.at(LBrace)
        };
        self.restore(state);
        record
    }

    // Lists.

    /// A bracketed list with commas between its elements. The current token
    /// is the opening bracket. `what` names the contents for messages.
    pub(crate) fn list(
        &mut self,
        close: Kind,
        kind: Kind,
        what: &str,
        at_elem: impl std::ops::Fn(&Self) -> bool,
        elem: impl FnMut(&mut Self),
    ) {
        let m = self.open();
        self.list_here(close, what, at_elem, elem);
        self.close(m, kind);
    }

    /// The same without a node of its own.
    pub(crate) fn list_here(
        &mut self,
        close: Kind,
        what: &str,
        at_elem: impl std::ops::Fn(&Self) -> bool,
        mut elem: impl FnMut(&mut Self),
    ) {
        self.list_entries(close, what, at_elem, |p| {
            elem(p);
            false
        });
    }

    /// A splice can supply a run including its separators. A computed
    /// field name, on the other hand, still needs its own separator.
    fn list_entries(
        &mut self,
        close: Kind,
        what: &str,
        at_elem: impl std::ops::Fn(&Self) -> bool,
        mut elem: impl FnMut(&mut Self) -> bool,
    ) {
        let open = self.tok(0);
        self.bump();
        // inside brackets, `{` after a path is a struct literal again
        let no_struct = self.enter_brackets();
        loop {
            if self.eat(close) {
                break;
            }
            if at_elem(self) {
                let (before, trouble) = (self.pos, self.trouble);
                let run = elem(self);
                if self.pos == before {
                    self.skip();
                }
                if self.trouble > trouble {
                    // the rest of a broken element says nothing new
                    self.skip_until(|p| p.at(Comma) || p.at(close) || p.gives_up_list(close));
                }
                if self.at(close) || self.eat(Comma) || (run && self.trouble == trouble) {
                    continue;
                }
                if at_elem(self) {
                    // two elements with nothing between them
                    self.expect_after(Comma, &format!("between {what}"));
                    continue;
                }
            }
            // a `{` that is no element starts a body: the list was not closed
            if self.gives_up_list(close) || self.at(LBrace) {
                self.unclosed(open, what);
                break;
            }
            let closer = close.describe();
            self.expected(&format!("`,` or {closer} in {what}"));
            self.skip();
        }
        self.leave_brackets(no_struct);
    }

    /// Whether the current token cannot be inside a list closed by `close`,
    /// so that the list's closing bracket must be missing.
    pub(crate) fn gives_up_list(&self, close: Kind) -> bool {
        let k = self.nth(0);
        k == Eof
            || (k != close && matches!(k, RParen | RBracket | RBrace))
            // in a list of fields a `;` is a slip for `,`; elsewhere it ends a statement
            || (k == Semi && close != RBrace)
            || ITEM_START.contains(&k)
            || matches!(k, Let | Return | While | For | Loop)
    }
}
