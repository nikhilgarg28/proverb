//! Types.

use crate::codes;
use crate::diag::Diagnostic;
use crate::kind::Kind::*;
use crate::parser::{Closed, P};

impl P<'_> {
    /// The explicitly selected trait application in a type or value path.
    pub(crate) fn qualified_path(&mut self) {
        let open = self.tok(0);
        self.bump();
        self.ty();
        self.expect(As, "`as` and a trait");
        self.ty();
        if !self.eat(Gt) {
            self.unclosed(open, "the qualified path");
        }
        self.expect(ColonColon, "`::` and a member name");
        self.expect(Ident, "a member name");
        if self.at(Lt) {
            self.generic_args();
        }
    }

    pub(crate) fn at_type_start(&self) -> bool {
        self.at_any(&[
            Ident, SelfUpper, Bang, Amp, At, LBracket, LParen, Fn, Extern, Pipe, Lt,
        ]) || self.anchored_type()
    }

    pub(crate) fn at_type_element(&self) -> bool {
        self.at_type_start() || (self.explicit_modules && self.at_attribute())
    }

    pub(crate) fn type_element(&mut self) {
        if self.explicit_modules && self.at_attribute() {
            let attributed = self.open();
            self.attributes();
            self.ty();
            self.close(attributed, AttributedForm);
        } else {
            self.ty();
        }
    }

    fn anchored_type(&self) -> bool {
        self.explicit_modules
            && ((self.at(ColonColon) && self.nth(1) == Ident)
                || (self.at(SelfLower) && self.nth(1) == ColonColon))
    }

    /// A type. `A -> B`, the type of a logic function, binds loosest.
    pub(crate) fn ty(&mut self) {
        let start = self.pos;
        let inner = self.ty_no_arrow();
        if self.pos > start && self.at(Arrow) {
            let m = self.open_before(inner);
            self.bump();
            self.ty();
            self.close(m, ArrowType);
        }
    }

    pub(crate) fn ty_no_arrow(&mut self) -> Closed {
        let m = self.open();
        let kind = match self.nth(0) {
            Bang => {
                self.bump();
                NeverType
            }
            Amp => {
                self.bump();
                self.eat(Mut);
                self.ty_no_arrow();
                RefType
            }
            At => {
                // the type of proofs of a proposition
                self.bump();
                if self.at(LParen) {
                    self.paren_expr();
                } else if self.at(Ident) || self.anchored_type() {
                    self.path_type();
                } else {
                    self.expected("a proposition after `@`");
                }
                ProofType
            }
            LBracket => {
                let open = self.tok(0);
                self.bump();
                self.ty();
                let kind = if self.eat(Semi) {
                    self.expr_in_brackets();
                    ArrayType
                } else {
                    SliceType
                };
                if !self.eat(RBracket) {
                    self.unclosed(open, "the array type");
                }
                kind
            }
            LParen => {
                self.list_here(
                    RParen,
                    "the types of a tuple",
                    P::at_type_element,
                    P::type_element,
                );
                TupleType
            }
            Fn | Extern => {
                self.eat(Extern);
                self.expect(Fn, "`fn`");
                if self.at(LParen) {
                    self.list_here(
                        RParen,
                        "the parameter types",
                        P::at_type_element,
                        P::type_element,
                    );
                } else {
                    self.expected("`(` and the parameter types");
                }
                if self.eat(Arrow) {
                    self.ty();
                }
                FnType
            }
            Pipe if self.at_exist_type() => {
                // the binders and body of a trait value type: `|S: A + B| Body`
                self.list_here(
                    Pipe,
                    "the binders of a trait value type",
                    |p| p.at(Ident),
                    |p| {
                        let m = p.open();
                        p.bump();
                        if p.eat(Colon) {
                            p.bounds();
                        }
                        p.close(m, ExistBinder);
                    },
                );
                self.ty();
                ExistType
            }
            Pipe => {
                // the type of a closure: `|x: A, B| -> C`
                self.list_here(
                    Pipe,
                    "the closure's parameter types",
                    P::at_type_element,
                    |p| {
                        let m = p.open();
                        p.attributes();
                        if p.at(Ident) && p.nth(1) == Colon {
                            p.bump();
                            p.bump();
                        }
                        p.ty();
                        p.close(m, Param);
                    },
                );
                if self.eat(Arrow) {
                    self.ty();
                }
                ClosureType
            }
            Lt => {
                self.qualified_path();
                QualifiedType
            }
            ColonColon | SelfLower if self.anchored_type() => {
                self.path_type_here();
                PathType
            }
            Ident | SelfUpper => {
                self.path_type_here();
                PathType
            }
            _ => {
                self.expected("a type");
                Error
            }
        };
        self.close(m, kind)
    }

    /// Whether a `|` opens the binders of a trait value type rather than a
    /// closure type: the matching `|` is followed by a type, not by `->`
    /// or the end of the type, and every binder is a name with bounds.
    fn at_exist_type(&self) -> bool {
        let mut depth = 0usize;
        let mut i = 1;
        loop {
            match self.nth(i) {
                Lt | LParen | LBracket => depth += 1,
                Gt | RParen | RBracket => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                Pipe if depth == 0 => break,
                Eof | LBrace | Semi => return false,
                _ => {}
            }
            i += 1;
        }
        // a binder list starts with a name, then `:` or `,` or the closing `|`
        if self.nth(1) != Ident || !matches!(self.nth(2), Colon | Comma | Pipe) {
            return false;
        }
        matches!(
            self.nth(i + 1),
            Ident | SelfUpper | Amp | LBracket | LParen | Fn | Extern | At | Bang
        )
    }

    fn path_type(&mut self) {
        let m = self.open();
        self.path_type_here();
        self.close(m, PathType);
    }

    /// `a::B<T>::C(t, u)`: a path, each part with its type arguments, then
    /// the logical indices of a permission or dependent type.
    fn path_type_here(&mut self) {
        if self.explicit_modules {
            self.eat(ColonColon);
        }
        loop {
            let seg = self.open();
            self.bump();
            if self.at(Lt) {
                self.generic_args();
            }
            self.close(seg, PathSeg);
            if !(self.at(ColonColon) && matches!(self.nth(1), Ident | SelfUpper | Lt)) {
                break;
            }
            self.bump();
            if self.at(Lt) {
                self.turbofish();
                self.generic_args();
                break;
            }
        }
        if self.at(LParen) {
            self.args(ValueArgs);
        }
    }

    /// `::<` is how Rust writes type arguments in an expression. The
    /// current token is the `<`; the `::` has been taken.
    pub(crate) fn turbofish(&mut self) {
        self.report(|p| {
            let before = p.prev_end();
            let span = crate::diag::Span::new(before - 2, before);
            Diagnostic::new(
                codes::TURBOFISH,
                "type arguments follow the name directly, with no `::`",
                span,
                "not needed",
            )
            .fix("remove the `::`", span, "")
        });
    }

    /// `<T, 4, "x">`
    pub(crate) fn generic_args(&mut self) {
        self.list(
            Gt,
            GenericArgs,
            "the type arguments",
            |p| p.at_type_start() || p.at_any(&[Int, Str, Char, True, False, Minus, LBrace]),
            |p| match p.nth(0) {
                Int | Str | Char | True | False | Minus => p.literal(),
                LBrace => {
                    p.block();
                }
                _ => p.ty(),
            },
        );
    }
}
