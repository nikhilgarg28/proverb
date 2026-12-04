//! Patterns.

use crate::kind::Kind::*;
use crate::parser::{Closed, P};

impl P<'_> {
    pub(crate) fn at_pat_start(&self) -> bool {
        self.at_any(&[
            Ident, Underscore, Int, Float, Str, Char, True, False, Minus, Mut, Amp, LParen,
            SelfUpper,
        ]) || self.anchored_pattern()
    }

    fn anchored_pattern(&self) -> bool {
        self.explicit_modules
            && ((self.at(ColonColon) && self.nth(1) == Ident)
                || (self.at(SelfLower) && self.nth(1) == ColonColon))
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
        let pattern_kind = if self.anchored_pattern() {
            Ident
        } else {
            self.nth(0)
        };
        let kind = match pattern_kind {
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
            Ident | SelfUpper => {
                let absolute = self.explicit_modules && self.eat(ColonColon);
                let single = !absolute && !matches!(self.nth(1), ColonColon | LParen | LBrace);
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
                                |p| p.at_any(&[Ident, DotDot]) || p.at_attribute(),
                                |p| {
                                    let m = p.open();
                                    p.attributes();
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
