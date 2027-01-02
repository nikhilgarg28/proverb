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
            Ident, SelfUpper, Bang, Amp, At, LBracket, LParen, Fn, Extern, Pipe, Lt, Dollar,
        ]) || self.anchored_type()
            || self.at_const_mark()
    }

    /// `const` before a pointer type in a C import block
    /// (`trust.import.types`): a mark on the path type that follows.
    fn at_const_mark(&self) -> bool {
        self.at(Const)
            && (matches!(self.nth(1), Ident | SelfUpper)
                || (self.explicit_modules && self.nth(1) == ColonColon))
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

    pub(crate) fn at_tuple_component(&self) -> bool {
        self.at_type_element() || (self.at(Ident) && self.nth(1) == Colon)
    }

    /// A component of a tuple type: a type, or `name: type`, whose name
    /// the later components' types may mention
    /// (`syntax.type.tuple.dependent`). The named form is a `Param`.
    fn tuple_component(&mut self) {
        if self.at(Ident) && self.nth(1) == Colon {
            let m = self.open();
            self.bump();
            self.bump();
            self.type_element();
            self.close(m, Param);
        } else {
            self.type_element();
        }
    }

    pub(crate) fn anchored_type(&self) -> bool {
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
            Dollar => {
                self.splice();
                MacroType
            }
            Ident if self.at_macro_call() => {
                self.macro_call();
                MacroType
            }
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
                } else if self.at_any(&[True, False]) {
                    // `@true` and `@false` (`syntax.type.proof`)
                    let lit = self.open();
                    self.bump();
                    self.close(lit, Lit);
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
                let outer = self.enter_brackets();
                self.ty();
                self.leave_brackets(outer);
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
                    P::at_tuple_component,
                    P::tuple_component,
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
                    self.result_ty();
                }
                // after a result the contract is the outer signature's
                if !self.in_result {
                    let mut left = vec!["needs", "gives"];
                    while let Some(i) = left.iter().position(|word| self.at_contract(word)) {
                        left.remove(i);
                        self.contract();
                    }
                }
                FnType
            }
            Pipe => {
                // the type of a closure: `|x: A, B| -> C`
                // an entry takes no attribute (`syntax.any.type`)
                self.list_here(
                    Pipe,
                    "the closure's parameter types",
                    P::at_type_start,
                    |p| {
                        let m = p.open();
                        if p.at(Ident) && p.nth(1) == Colon {
                            p.bump();
                            p.bump();
                        }
                        p.closure_entry();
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
                self.path_type_here(true);
                PathType
            }
            Ident | SelfUpper => {
                self.path_type_here(true);
                PathType
            }
            // `const Ptr<T>`: the mark is the path type's first token;
            // name resolution says where it may stand
            Const if self.at_const_mark() => {
                self.bump();
                self.path_type_here(true);
                PathType
            }
            _ => {
                self.expected("a type");
                Error
            }
        };
        self.close(m, kind)
    }

    /// What stands between a closure type's bars after an entry's name:
    /// a type, or bounds (`syntax.any.type`). The parser does not know
    /// whether the bars are the hidden types of a trait value, which take
    /// bounds, or a closure's parameters, which take one type each; name
    /// resolution does. One type alone keeps the tree it always had.
    fn closure_entry(&mut self) {
        // `?A` and `!A` begin bounds; any other `!` is the type `!`
        if self.at(Question)
            || (self.at(Bang) && matches!(self.nth(1), Ident | SelfUpper | ColonColon))
        {
            self.bounds();
            return;
        }
        let start = self.pos;
        // a hidden type's bound may fix associated types
        self.bound_args = self.at_any(&[Ident, SelfUpper, ColonColon]);
        let first = self.ty_no_arrow();
        self.bound_args = false;
        if self.pos == start {
            return;
        }
        if self.at(Arrow) {
            let m = self.open_before(first);
            self.bump();
            self.ty();
            self.close(m, ArrowType);
        } else if self.at(Plus) {
            let b = self.open_before(first);
            let b = self.close(b, Bound);
            let m = self.open_before(b);
            while self.eat(Plus) {
                self.bound();
            }
            self.close(m, Bounds);
        }
    }

    fn path_type(&mut self) {
        let m = self.open();
        self.path_type_here(true);
        self.close(m, PathType);
    }

    /// `a::B<T>::C(t, u)`: a path, each part with its type arguments, then
    /// the logical indices of a permission or dependent type, if `values`.
    pub(crate) fn path_type_here(&mut self, values: bool) {
        let bindings = std::mem::take(&mut self.bound_args);
        if self.explicit_modules {
            self.eat(ColonColon);
        }
        loop {
            let seg = self.open();
            self.bump();
            if self.at(Lt) {
                self.generic_args_with(bindings);
            }
            self.close(seg, PathSeg);
            if !(self.at(ColonColon) && matches!(self.nth(1), Ident | SelfUpper | Lt)) {
                break;
            }
            self.bump();
            if self.at(Lt) {
                self.turbofish();
                self.generic_args_with(bindings);
                break;
            }
        }
        if values && self.at(LParen) {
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
        self.generic_args_with(false);
    }

    /// Type arguments, then `N = U` fixing an associated type, which is
    /// written only in a bound's trait (`syntax.generics`); elsewhere it is
    /// read and reported.
    pub(crate) fn generic_args_with(&mut self, bindings: bool) {
        let mut bound = false;
        self.list(
            Gt,
            GenericArgs,
            "the type arguments",
            P::at_generic_arg,
            |p| {
                if p.at(Ident) && p.nth(1) == Eq {
                    bound = true;
                    p.type_binding(bindings);
                } else {
                    if bound {
                        p.binding_place(
                            "the type arguments come before the associated types they fix",
                            "after an associated type",
                        );
                    }
                    p.generic_arg();
                }
            },
        );
    }

    /// `N = U`: the associated type `N` of a bound's trait is `U`.
    fn type_binding(&mut self, allowed: bool) {
        let m = self.open();
        if !allowed {
            self.binding_place(
                "an associated type is fixed only in a bound",
                "not in a bound",
            );
        }
        self.bump();
        self.bump();
        self.ty();
        self.close(m, TypeBinding);
    }

    fn binding_place(&mut self, msg: &str, label: &str) {
        self.report(|p| Diagnostic::new(codes::BINDING_PLACE, msg, p.tok(0).span(), label));
    }

    pub(crate) fn at_generic_arg(&self) -> bool {
        self.at_type_start() || self.at_any(&[Int, Str, Char, True, False, Minus, LBrace])
    }

    /// One generic argument, or a generic parameter's default
    /// (`gen.param.default`): a type, a literal or a block.
    pub(crate) fn generic_arg(&mut self) {
        match self.nth(0) {
            Int | Str | Char | True | False | Minus => self.literal(),
            LBrace => {
                self.block();
            }
            _ => self.ty(),
        }
    }
}
