//! Patterns.

use crate::codes;
use crate::diag::Diagnostic;
use crate::kind::Kind::*;
use crate::parser::{Closed, P};

impl P<'_> {
    pub(crate) fn at_pat_start(&self) -> bool {
        self.at_any(&[
            Ident, Underscore, Int, Float, Str, Char, True, False, Minus, Mut, Amp, LParen,
            LBracket, SelfUpper, DotDotEq, Dollar,
        ]) || (self.at(DotDot) && self.at_range_end_start(1))
            || self.anchored_pattern()
    }

    fn anchored_pattern(&self) -> bool {
        self.explicit_modules
            && ((self.at(ColonColon) && self.nth(1) == Ident)
                || (self.at(SelfLower) && self.nth(1) == ColonColon))
    }

    /// Whether the token `n` ahead can begin the end of a range pattern: a
    /// literal or a path (`ops.pat.range`).
    fn at_range_end_start(&self, n: usize) -> bool {
        match self.nth(n) {
            Int | Float | Char | Ident | SelfUpper => true,
            Minus => matches!(self.nth(n + 1), Int | Float),
            ColonColon => self.explicit_modules && self.nth(n + 1) == Ident,
            _ => false,
        }
    }

    /// A pattern that may have alternatives at its top, `p | q`
    /// (`ops.pat.or`): where a pattern ends at `=>`, `=`, `in`, `if`, or a
    /// closing bracket. A closure's or a function's parameters take
    /// [`P::pat`], where `|` closes the list.
    pub(crate) fn pat_top(&mut self) {
        let first = self.pat();
        if self.at(Pipe) && !self.joint(0) {
            let m = self.open_before(first);
            while self.at(Pipe) && !self.joint(0) {
                self.bump();
                if self.at_pat_start() {
                    self.pat();
                } else {
                    self.expected("a pattern after `|`");
                    break;
                }
            }
            self.close(m, OrPat);
        }
    }

    /// One alternative: a pattern with no `|` at its top. `x @ p` binds the
    /// value `p` matches (`ops.pat.bind`); after any other pattern, `@`
    /// names the proof a constructor of a proposition was built from. Which
    /// of the two a single name before `@` makes is for name resolution.
    pub(crate) fn pat(&mut self) -> Closed {
        let (inner, kind) = self.pat_range();
        if !self.at(At) {
            return inner;
        }
        let m = self.open_before(inner);
        self.bump();
        if kind == IdentPat {
            if self.at_pat_start() {
                self.pat();
            } else {
                self.expected("a pattern after `@`");
            }
            self.close(m, BindPat)
        } else {
            self.proof_names();
            self.close(m, WitnessPat)
        }
    }

    /// What follows `@` after a proposition's arm: a name or `_` for the
    /// proof of its condition, or `(h1, .., hn)`, one for the proof of each
    /// of the condition's parts (`logic.prop.match.parts`).
    fn proof_names(&mut self) {
        if self.at(LParen) && self.nth(1) != RParen {
            self.list_here(
                RParen,
                "the names of the proofs",
                |p| p.at_any(&[Ident, Underscore]),
                |p| p.bump(),
            );
        } else if !self.eat(Ident) && !self.eat(Underscore) {
            self.expected("a name for the proof");
        }
    }

    /// A pattern, or a range of two (`ops.pat.range`): `a..=b`, `a..b`,
    /// `a..`, `..=b` or `..b`, each end a literal or a path.
    fn pat_range(&mut self) -> (Closed, crate::Kind) {
        if self.at_any(&[DotDot, DotDotEq]) {
            let m = self.open();
            self.bump();
            if self.at_range_end_start(0) {
                self.range_end();
            } else {
                self.expected("the end of the range");
            }
            return (self.close(m, RangePat), RangePat);
        }
        let (start, kind) = self.pat_inner();
        if self.at_any(&[DotDot, DotDotEq]) && matches!(kind, LitPat | IdentPat | PathPat) {
            let m = self.open_before(start);
            let inclusive = self.at(DotDotEq);
            self.bump();
            if self.at_range_end_start(0) {
                self.range_end();
            } else if inclusive {
                self.expected("the end of the range");
            }
            return (self.close(m, RangePat), RangePat);
        }
        (start, kind)
    }

    /// The end of a range pattern: a literal, or a path to a constant.
    fn range_end(&mut self) {
        let (_, kind) = self.pat_inner();
        if !matches!(kind, LitPat | IdentPat | PathPat) {
            self.expected("a literal or a constant as the end of the range");
        }
    }

    fn at_pattern_element(&self) -> bool {
        self.at_pat_start() || self.at(DotDot) || (self.explicit_modules && self.at_attribute())
    }

    fn pattern_element(&mut self) {
        if self.explicit_modules && self.at_attribute() {
            let attributed = self.open();
            self.attributes();
            self.pat_top();
            self.close(attributed, AttributedForm);
        } else {
            self.pat_top();
        }
    }

    /// `(p, .., q)`, the parts of a tuple, a tuple struct or a variant, or
    /// `[p, .., q]`, of a slice (`ops.pat.forms`): `..` stands for the parts
    /// not named, at most once, and in a slice `rest @ ..` binds them
    /// (`ops.pat.slice`). Whether the list is one pattern with no `,` and
    /// no `..`, for telling `(p)` from `(p,)` and `(..)`.
    /// `<S, _>` after `::` in a pattern: a name or `_` for each hidden
    /// type or logical value of a trait value, in order.
    fn any_names(&mut self) {
        self.list(
            Gt,
            AnyNames,
            "the names of the hidden types",
            |p| p.at(Underscore) || p.at_type_start(),
            |p| {
                if p.at_any(&[Ident, Underscore]) && matches!(p.nth(1), Comma | Gt) {
                    p.bump();
                } else {
                    p.expected("a name or `_` for each hidden type");
                }
            },
        );
    }

    fn positional_patterns(&mut self, close: crate::Kind, what: &str) -> bool {
        let mut rest = false;
        let mut count = 0;
        let mut trailing = false;
        self.list_here(close, what, P::at_pattern_element, |p| {
            count += 1;
            let binds_rest = p.at(Ident) && p.nth(1) == At && p.nth(2) == DotDot
                || p.at(Mut) && p.nth(1) == Ident && p.nth(2) == At && p.nth(3) == DotDot;
            let bare_rest = p.at(DotDot) && !p.at_range_end_start(1);
            if !binds_rest && !bare_rest {
                p.pattern_element();
                trailing = p.at(Comma);
                return;
            }
            let m = p.open();
            if rest {
                p.report(|p| {
                    Diagnostic::new(
                        codes::EXPECTED,
                        "`..` appears at most once in a pattern",
                        p.tok(0).span(),
                        "a second `..`",
                    )
                });
            }
            rest = true;
            if binds_rest {
                let name = p.open();
                p.eat(Mut);
                p.bump();
                p.close(name, IdentPat);
                p.bump(); // @
                let r = p.open();
                p.bump();
                p.close(r, RestPat);
                p.close(m, BindPat);
            } else {
                p.bump();
                p.close(m, RestPat);
            }
            trailing = p.at(Comma);
        });
        count == 1 && !trailing && !rest
    }

    fn pat_inner(&mut self) -> (Closed, crate::Kind) {
        let m = self.open();
        let pattern_kind = if self.anchored_pattern() {
            Ident
        } else {
            self.nth(0)
        };
        let kind = match pattern_kind {
            Dollar => {
                self.splice();
                MacroPat
            }
            Ident if self.at(Ident) && self.at_macro_call() => {
                self.macro_call();
                MacroPat
            }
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
                // `(p)` is `p` in brackets; `()`, `(p,)` and `(p, q)` are tuples
                if self.positional_patterns(RParen, "the patterns of a tuple") {
                    ParenPat
                } else {
                    TuplePat
                }
            }
            LBracket => {
                self.positional_patterns(RBracket, "the patterns of a slice");
                SlicePat
            }
            Ident | SelfUpper => {
                let absolute = self.explicit_modules && self.eat(ColonColon);
                // before the body of a `using`, a `{` is the body's
                let brace = self.nth(1) == LBrace && !self.no_struct;
                // in a pattern `<` after a name always begins its type
                // arguments: no comparison can stand there
                let single =
                    !absolute && !matches!(self.nth(1), ColonColon | LParen | Lt) && !brace;
                self.bump();
                if single {
                    // a new name, or a constant or variant with nothing in it
                    IdentPat
                } else {
                    if self.at(Lt) {
                        self.generic_args();
                    }
                    // `::<S, _>` names the hidden types of a trait value
                    // (`syntax.any.pattern`)
                    let mut names = false;
                    while self.at(ColonColon) {
                        self.bump();
                        if self.at(Lt) {
                            self.any_names();
                            names = true;
                            break;
                        }
                        if !self.expect(Ident, "a name") {
                            break;
                        }
                        if self.at(Lt) {
                            self.generic_args();
                        }
                    }
                    if names && !self.at(LParen) {
                        self.expected("`(` and the pattern of what the trait value holds");
                    }
                    match self.nth(0) {
                        LParen => {
                            self.positional_patterns(RParen, "the patterns");
                            TupleStructPat
                        }
                        LBrace if !self.no_struct => {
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
                                        p.pat_top();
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
        (self.close(m, kind), kind)
    }
}
