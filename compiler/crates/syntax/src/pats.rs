//! Patterns.

use crate::kind::Kind::*;
use crate::parser::{Closed, P};

impl P<'_> {
    pub(crate) fn at_pat_start(&self) -> bool {
        self.at_any(&[
            Ident, Underscore, Int, Float, Str, Char, True, False, Minus, Mut, Amp, LParen,
            SelfUpper,
        ])
    }

    /// A pattern. `P @ name` also names the proof a constructor of a
    /// proposition was built from.
    pub(crate) fn pat(&mut self) {
        let inner = self.pat_inner();
        if self.at(At) {
            let m = self.open_before(inner);
            self.bump();
            if !self.eat(Ident) && !self.eat(Underscore) {
                self.expected("a name for the proof");
            }
            self.close(m, WitnessPat);
        }
    }

    fn pat_inner(&mut self) -> Closed {
        let m = self.open();
        let kind = match self.nth(0) {
            Underscore => {
                self.bump();
                WildPat
            }
            Int | Float | Str | Char | True | False => {
                self.bump();
                LitPat
            }
            Minus if matches!(self.nth(1), Int | Float) => {
                self.bump_n(2);
                LitPat
            }
            Mut => {
                self.bump();
                self.expect(Ident, "a name");
                IdentPat
            }
            Amp => {
                self.bump();
                self.eat(Mut);
                self.pat();
                RefPat
            }
            LParen => {
                self.list_here(RParen, "the patterns of a tuple", P::at_pat_start, P::pat);
                TuplePat
            }
            Ident if self.at_macro_call() => {
                self.macro_call();
                MacroPat
            }
            Ident | SelfUpper => {
                let single = !matches!(self.nth(1), ColonColon | LParen | LBrace);
                self.bump();
                if single {
                    // a new name, or a constant or variant with nothing in it
                    IdentPat
                } else {
                    while self.at(ColonColon) {
                        self.bump();
                        if !self.expect(Ident, "a name") {
                            break;
                        }
                    }
                    match self.nth(0) {
                        LParen => {
                            self.list_here(RParen, "the patterns", P::at_pat_start, P::pat);
                            TupleStructPat
                        }
                        LBrace => {
                            self.list_here(
                                RBrace,
                                "the fields of the pattern",
                                |p| p.at_any(&[Ident, DotDot]),
                                |p| {
                                    let m = p.open();
                                    if p.eat(DotDot) {
                                        p.close(m, RestPat);
                                        return;
                                    }
                                    p.bump();
                                    if p.eat(Colon) {
                                        p.pat();
                                    }
                                    p.close(m, FieldPat);
                                },
                            );
                            StructPat
                        }
                        _ => PathPat,
                    }
                }
            }
            _ => {
                self.expected("a pattern");
                Error
            }
        };
        self.close(m, kind)
    }
}
