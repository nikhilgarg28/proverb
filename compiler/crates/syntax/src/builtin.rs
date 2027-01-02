//! The built-in bang forms (`builtin.syntax`): `name!(..)` with a bare name.
//!
//! Every form is read the same way: the name, `!`, then its arguments in
//! parentheses. What the arguments may be is the form's own, and is given by
//! [`FORMS`]. A name that is not in the table still reads as a form, as
//! [`Kind::BangExpr`], so that a later stage can say the name is unknown; the
//! parser does not decide which names exist.
//!
//! `prove!` and `unfold!` start with keywords and are read where the other
//! keyword forms are.

use crate::codes;
use crate::diag::{Diagnostic, Span};
use crate::kind::Kind::{self, *};
use crate::parser::{Closed, P};

/// What a form takes between its parentheses.
#[derive(Clone, Copy)]
enum Arguments {
    /// Nothing: `abort!()`.
    None,
    /// Between `min` and `max` expressions, separated by `,`.
    Exprs {
        min: usize,
        max: usize,
        what: &'static str,
    },
    /// One formatting literal, `f".."`.
    Format,
    /// A configuration predicate (`cfg.helpers`), read by its own grammar.
    Predicate,
    /// A struct type and one field name (`layout.offset`).
    Offset,
    /// An expression, `,`, a pattern and an optional `if` guard
    /// (`logic.matches`), read as a `match` arm's pattern and guard.
    Match,
}

pub(crate) struct Form {
    pub(crate) name: &'static str,
    kind: Kind,
    arguments: Arguments,
}

const fn exprs(min: usize, max: usize, what: &'static str) -> Arguments {
    Arguments::Exprs { min, max, what }
}

/// The forms of chapter 20 whose name is not a keyword.
const FORMS: &[Form] = &[
    Form {
        name: "offset_of",
        kind: OffsetExpr,
        arguments: Arguments::Offset,
    },
    Form {
        name: "snap",
        kind: SnapExpr,
        arguments: exprs(1, 1, "the captured place"),
    },
    Form {
        name: "model",
        kind: ModelExpr,
        arguments: exprs(1, 1, "the captured place"),
    },
    Form {
        name: "final",
        kind: FinalExpr,
        arguments: exprs(1, 1, "the captured place"),
    },
    Form {
        name: "held",
        kind: HeldExpr,
        arguments: exprs(1, 1, "the value to hold"),
    },
    Form {
        name: "assume",
        kind: AssumeExpr,
        arguments: exprs(1, 1, "the assumed proposition"),
    },
    Form {
        name: "decide",
        kind: DecideExpr,
        arguments: exprs(1, 1, "the decided proposition"),
    },
    // the names are counted where they are resolved (`logic.strategy.names`)
    Form {
        name: "names",
        kind: NamesExpr,
        arguments: exprs(0, usize::MAX, "paths to logic fns"),
    },
    Form {
        name: "classical",
        kind: ClassicalExpr,
        arguments: exprs(1, 1, "the proposition to split on"),
    },
    Form {
        name: "cfg",
        kind: CfgExpr,
        arguments: Arguments::Predicate,
    },
    Form {
        name: "abort",
        kind: AbortExpr,
        arguments: Arguments::None,
    },
    Form {
        name: "debug",
        kind: DebugExpr,
        arguments: Arguments::Format,
    },
    Form {
        name: "assert",
        kind: AssertExpr,
        arguments: exprs(1, 2, "a condition and an optional message"),
    },
    Form {
        name: "matches",
        kind: MatchesExpr,
        arguments: Arguments::Match,
    },
    Form {
        name: "assert_eq",
        kind: AssertEqExpr,
        arguments: exprs(2, 3, "two values and an optional message"),
    },
];

/// The form a bare name names, if it is one of chapter 20's.
pub(crate) fn form(name: &str) -> Option<&'static Form> {
    FORMS.iter().find(|f| f.name == name)
}

/// Whether `name!` is a built-in form, including the keyword ones.
pub(crate) fn is_builtin(name: &str) -> bool {
    form(name).is_some() || matches!(name, "prove" | "unfold")
}

impl P<'_> {
    /// At `name !`: read the form and return its kind. The caller has
    /// opened the node.
    pub(crate) fn bang_form(&mut self) -> Kind {
        let name = self.text_of(0);
        let form = form(name);
        if form.is_none() {
            // not a form of chapter 20: the name of a macro
            // (`macro.use.call`), a path the later stages resolve
            let path = self.open();
            let seg = self.open();
            self.bump();
            self.close(seg, PathSeg);
            self.close(path, PathExpr);
            self.bump();
        } else {
            self.bump_n(2);
        }
        let (kind, arguments) = match form {
            Some(f) => (f.kind, f.arguments),
            None => (BangExpr, exprs(0, usize::MAX, "")),
        };
        if !self.at(LParen) {
            self.expected(&format!("`(` after `{name}!`"));
            return kind;
        }
        match arguments {
            Arguments::None => {
                self.bump();
                self.expect(
                    RParen,
                    &format!("`)` because `{name}!()` takes no arguments"),
                );
            }
            Arguments::Predicate => self.cfg_arguments(),
            Arguments::Offset => {
                self.bump();
                self.ty();
                self.expect(Comma, "a comma before the field name");
                if !self.eat(Int) {
                    self.expect(Ident, "a field name");
                }
                self.expect(RParen, "a closing parenthesis after the field");
            }
            Arguments::Match => {
                let open = self.tok(0);
                self.bump();
                let no_struct = self.enter_brackets();
                self.expr();
                if self.expect(Comma, "`,` and the pattern to match") {
                    self.pat_top();
                    if self.eat(If) {
                        self.expr();
                    }
                }
                self.eat(Comma);
                self.leave_brackets(no_struct);
                if !self.eat(RParen) {
                    self.unclosed(open, "the arguments");
                }
            }
            Arguments::Format => {
                let open = self.tok(0);
                self.bump();
                if self.at(FormatStart) {
                    self.format_literal();
                } else {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            format!("`{name}!` takes one formatting literal, `f\"..\"`"),
                            p.tok(0).span(),
                            "not a formatting literal",
                        )
                    });
                    self.skip_until(|p| p.at(RParen));
                }
                if !self.eat(RParen) {
                    self.unclosed(open, "the arguments");
                }
            }
            Arguments::Exprs { min, max, what } => {
                let open = self.tok(0);
                let start = self.save();
                let mut count = 0;
                self.list_here(RParen, "the arguments", P::at_expr_start, |p| {
                    count += 1;
                    if kind == BangExpr && p.at(Ident) && p.nth(1) == Eq {
                        let option = p.open();
                        p.bump_n(2);
                        p.expr();
                        p.close(option, MacroOption);
                    } else {
                        p.expr();
                    }
                });
                if (count < min || count > max) && !self.errors_since(&start) {
                    let span = Span::new(open.start, self.tok_before().end);
                    let message = format!("`{name}!` takes {what}");
                    let found = match count {
                        0 => "no arguments".to_string(),
                        1 => "one argument".to_string(),
                        n => format!("{n} arguments"),
                    };
                    self.report(|_| Diagnostic::new(codes::EXPECTED, message, span, found));
                }
            }
        }
        kind
    }
}

/// Whether `spec`, the text of a hole after its `:`, is a format
/// (`text.fmt.holes`): `[[fill] align] [+] [#] [0] [width] [.precision] [type]`,
/// where align is one of `<` `^` `>` and type one of `?` `x` `X` `b` `e`.
pub(crate) fn valid_format(spec: &str) -> bool {
    let mut rest = spec;
    let align = |c: char| matches!(c, '<' | '^' | '>');
    let mut chars = rest.chars();
    match (chars.next(), chars.next()) {
        (Some(fill), Some(a)) if align(a) && fill != '{' && fill != '}' => {
            rest = &rest[fill.len_utf8() + 1..];
        }
        (Some(a), _) if align(a) => rest = &rest[1..],
        _ => {}
    }
    for mark in ["+", "#", "0"] {
        rest = rest.strip_prefix(mark).unwrap_or(rest);
    }
    let digits = |s: &str| s.len() - s.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    rest = &rest[digits(rest)..];
    if let Some(after) = rest.strip_prefix('.') {
        let n = digits(after);
        if n == 0 {
            return false;
        }
        rest = &after[n..];
    }
    matches!(rest, "" | "?" | "x" | "X" | "b" | "e")
}

impl P<'_> {
    /// `f".."`, with the current token its `FormatStart`.
    pub(crate) fn format_literal(&mut self) -> Closed {
        let m = self.open();
        self.bump();
        loop {
            match self.nth(0) {
                FormatText => self.bump(),
                FormatEnd => {
                    self.bump();
                    break;
                }
                LBrace => {
                    let hole_start = self.tok(0).start;
                    let hole = self.open();
                    self.bump();
                    if self.at(RBrace) || self.at(FormatSpec) {
                        self.report(|p| {
                            Diagnostic::new(
                                codes::BAD_FORMAT,
                                "a hole of a formatting literal names no place",
                                p.tok(0).span(),
                                "expected a place before this",
                            )
                            .help("write the place to show, as in `{count}`, or `{{` for a brace")
                        });
                    } else {
                        self.expr_in_brackets();
                    }
                    if self.at(FormatSpec) {
                        let spec = self.tok(0);
                        let text = &self.text[spec.start as usize + 1..spec.end as usize];
                        if !valid_format(text) {
                            let written = text.to_string();
                            self.report(|_| {
                                Diagnostic::new(
                                    codes::BAD_FORMAT,
                                    format!("`{written}` is not a format"),
                                    spec.span(),
                                    "not a format",
                                )
                                .note("a format is `[[fill]align][+][#][0][width][.precision][type]`, where align is `<`, `^` or `>` and type is `?`, `x`, `X`, `b` or `e`")
                            });
                        }
                        self.bump();
                    }
                    if !self.eat(RBrace) {
                        // a hole holds one place; when the lexer found the
                        // hole unclosed it has said so already
                        if !self.unclosed.contains(&hole_start) {
                            self.expected("`}` after the place in the hole");
                        }
                        self.skip_until(|p| p.at_any(&[RBrace, FormatEnd, FormatText]));
                        self.eat(RBrace);
                    }
                    self.close(hole, FormatHole);
                }
                // the lexer reported a literal that ends with its line
                _ => break,
            }
        }
        self.close(m, FormatLit)
    }
}
