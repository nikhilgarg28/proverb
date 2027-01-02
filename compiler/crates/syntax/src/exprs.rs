//! Statements and expressions.

use crate::codes;
use crate::diag::{Diagnostic, Span};
use crate::items::ITEM_START;
use crate::kind::Kind::{self, *};
use crate::lex::Tok;
use crate::parser::{Closed, P};

/// How tightly an operator holds what is to its left and to its right.
/// Higher holds tighter. An operator whose left number is lower than its
/// right groups to the left: `a - b - c` is `(a - b) - c`.
#[derive(Clone, Copy)]
struct Infix {
    left: u8,
    right: u8,
    /// how many tokens the operator is: `>>=` is three
    tokens: usize,
    class: Class,
}

#[derive(Clone, Copy, PartialEq)]
enum Class {
    Assign,
    Range,
    Compare,
    Cast,
    Other,
}

const PREFIX: u8 = 29;

/// Which way a comparison points, for chains (`ops.compare.chain`).
#[derive(Clone, Copy, PartialEq)]
enum Direction {
    Up,
    Down,
    Equal,
    Unequal,
}

impl Direction {
    fn ordered(self) -> bool {
        matches!(self, Direction::Up | Direction::Down)
    }
}

impl P<'_> {
    /// The operator at the current token, if one is there.
    fn infix(&self) -> Option<Infix> {
        let op = |left, right, tokens, class| {
            Some(Infix {
                left,
                right,
                tokens,
                class,
            })
        };
        // two of `<`, `>`, `&`, `|` that touch are one operator
        let joined = |n: usize, k: Kind| (0..n).all(|i| self.joint(i)) && self.nth(n) == k;
        match self.nth(0) {
            Eq | PlusEq | MinusEq | StarEq | SlashEq | PercentEq | CaretEq => {
                op(2, 1, 1, Class::Assign)
            }
            DotDot | DotDotEq => op(4, 5, 1, Class::Range),
            Implies => op(9, 8, 1, Class::Other),
            EqEq | Ne | EqEqEq | NeEq => op(14, 15, 1, Class::Compare),
            Lt if joined(1, Lt) && joined(2, Eq) => op(2, 1, 3, Class::Assign),
            Lt if joined(1, Lt) => op(22, 23, 2, Class::Other),
            Lt if joined(1, Implies) => op(6, 7, 2, Class::Other),
            Lt if joined(1, Eq) => op(14, 15, 2, Class::Compare),
            Lt => op(14, 15, 1, Class::Compare),
            Gt if joined(1, Gt) && joined(2, Eq) => op(2, 1, 3, Class::Assign),
            Gt if joined(1, Gt) => op(22, 23, 2, Class::Other),
            Gt if joined(1, Eq) => op(14, 15, 2, Class::Compare),
            Gt => op(14, 15, 1, Class::Compare),
            Pipe if joined(1, Pipe) => op(10, 11, 2, Class::Other),
            Pipe if joined(1, Eq) => op(2, 1, 2, Class::Assign),
            Pipe => op(16, 17, 1, Class::Other),
            Amp if joined(1, Amp) => op(12, 13, 2, Class::Other),
            Amp if joined(1, Eq) => op(2, 1, 2, Class::Assign),
            Amp => op(20, 21, 1, Class::Other),
            Caret => op(18, 19, 1, Class::Other),
            Plus | Minus => op(24, 25, 1, Class::Other),
            Star | Slash | Percent => op(26, 27, 1, Class::Other),
            As => op(28, 28, 1, Class::Cast),
            _ => None,
        }
    }

    pub(crate) fn at_expr_start(&self) -> bool {
        self.at_any(&[
            Ident,
            Int,
            Float,
            Str,
            FormatStart,
            Char,
            Underscore,
            LParen,
            LBrace,
            LBracket,
            Minus,
            Bang,
            Star,
            Amp,
            Pipe,
            DotDot,
            True,
            False,
            If,
            Match,
            While,
            Loop,
            For,
            Return,
            Break,
            Continue,
            Move,
            Forall,
            Exists,
            Prove,
            Unfold,
            Using,
            Try,
            Asm,
            SelfLower,
            SelfUpper,
            Lt,
        ]) || (self.explicit_modules
            && (self.at_attribute() || self.at(ColonColon) && self.nth(1) == Ident))
            || self.at_any(&[TemplateOpen, Dollar])
    }

    /// An expression that is complete at its closing brace when it starts a
    /// statement: `if c { a } else { b }` needs no `;` after it.
    fn at_block_like(&self) -> bool {
        self.at_any(&[If, Match, While, Loop, For, LBrace, Using, Try, Asm])
    }

    pub(crate) fn expr(&mut self) {
        self.expr_bp(0);
    }

    /// An expression in the head of `if`, `while`, `for`, `match` or
    /// `using`, where a `{` opens the body.
    pub(crate) fn head_expr(&mut self) {
        let before = std::mem::replace(&mut self.no_struct, true);
        self.expr();
        self.no_struct = before;
    }

    /// The condition of `if` or `while`: links joined by `&&`, each a
    /// Boolean expression or `let p = e` (`ops.match.if-let`).
    pub(crate) fn condition(&mut self) {
        let before = std::mem::replace(&mut self.no_struct, true);
        self.link = true;
        self.expr();
        self.link = false;
        self.no_struct = before;
    }

    /// `let p = e` in a condition. The expression holds no `&&` or `||`
    /// outside brackets. Read where it may not stand too, and reported.
    fn let_link(&mut self, link: bool) -> Closed {
        if !link {
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "a `let` here is not a link of a condition",
                    p.tok(0).span(),
                    "not a link",
                )
                .note(
                    "`let p = e` stands in the condition of `if` or `while`, \
                     alone or joined to other links by `&&`, never in brackets or after `!`",
                )
            });
        }
        let m = self.open();
        self.bump();
        self.pat_top();
        // `let p # (st) = e` names the proofs its value's call gives
        // (`ops.for.place`)
        if self.eat(Hash) {
            self.entry_names();
        }
        self.expect(Eq, "`=` and the value to match");
        // above `&&`, so that `&&` and `||` end the value
        self.expr_bp(13);
        self.close(m, LetExpr)
    }

    /// An expression inside brackets of its own, where `{` after a path is
    /// a struct literal again.
    pub(crate) fn expr_in_brackets(&mut self) {
        let before = self.enter_brackets();
        self.expr();
        self.leave_brackets(before);
    }

    fn expr_bp(&mut self, min: u8) -> Option<Closed> {
        if self.explicit_modules && self.at_attribute() {
            let attributed = self.open();
            self.attributes();
            self.expr_bp(min);
            return Some(self.close(attributed, AttributedForm));
        }
        // a range is not a bound of a range (`ops.precedence.chain`)
        let mut ranged = self.at_any(&[DotDot, DotDotEq]).then(|| self.op_span(1));
        // a `let` link stands at the top of a condition, or after `&&` there
        let link = std::mem::replace(&mut self.link, false);
        let first = self.pos;
        let mut has_let = self.at(Let);
        let mut lhs = if has_let {
            self.let_link(link)
        } else {
            match self.prefix_expr() {
                Some(lhs) => lhs,
                None => {
                    self.had_let = false;
                    return None;
                }
            }
        };
        while let Some(op) = self.infix() {
            if op.left < min || (op.class == Class::Cast && self.no_cast) {
                break;
            }
            let and = op.class == Class::Other && self.at(Amp) && op.tokens == 2;
            if !and && (has_let || self.nth(op.tokens) == Let) {
                let span = self.op_span(op.tokens);
                let text = self.text_at(span).to_string();
                self.report(|_| {
                    Diagnostic::new(
                        codes::EXPECTED,
                        format!("a `let` is not an operand of `{text}`"),
                        span,
                        "here",
                    )
                    .note("the links of a condition are joined by `&&` alone")
                    .help("put the `let` in a condition of its own, or write a `match`")
                });
            }
            if !and {
                has_let = false;
            }
            let m = self.open_before(lhs);
            match op.class {
                Class::Cast => {
                    self.bump();
                    self.ty_no_arrow();
                    lhs = self.close(m, CastExpr);
                    continue;
                }
                Class::Range => {
                    let span = self.op_span(1);
                    if let Some(first) = ranged {
                        self.report(|_| {
                            Diagnostic::new(
                                codes::CHAINED_RANGE,
                                "a range cannot be a bound of another range",
                                span,
                                "the second range",
                            )
                            .also(first, "the first range")
                            .help("put the range that is a bound in parentheses")
                        });
                    }
                    ranged = Some(span);
                    self.bump();
                    // `a..` has no right side
                    if self.at_expr_start() && !(self.no_struct && self.at(LBrace)) {
                        self.expr_bp(op.right);
                    }
                    lhs = self.close(m, RangeExpr);
                    continue;
                }
                Class::Compare => {
                    lhs = self.comparisons(m, op, min);
                    ranged = None;
                    continue;
                }
                Class::Assign | Class::Other => {}
            }
            ranged = None;
            let plain_assign = op.class == Class::Assign && self.at(Eq);
            let outer = self.macro_result;
            if op.class == Class::Assign
                && self.macro_locals.mark() != 0
                && self.pos == first + 1
                && self.tok_before().kind == Ident
                && self.at_any(&[Eq, PlusEq])
            {
                let local = self.text_at(self.tok_before().span());
                self.macro_result = self.macro_locals.get(local).or(outer);
            }
            self.bump_n(op.tokens);
            self.link = link && and;
            let rhs = self.expr_bp(op.right);
            self.macro_result = outer;
            has_let |= and && self.had_let;
            if op.class == Class::Assign {
                // `x = e by p` proves `e`; `x += e by p` proves the `+=`
                // (`ops.by.target`)
                if plain_assign
                    && let Some(rhs) = rhs
                    && !self.outer_by
                    && self.at_word(0, "by")
                {
                    self.by_suffix(rhs, true);
                }
                lhs = self.close(m, AssignExpr);
                if !self.outer_by && self.at_word(0, "by") {
                    lhs = self.by_suffix(lhs, true);
                }
                continue;
            }
            lhs = self.close(m, BinExpr);
        }
        // `e by p` where an expression ends (`ops.by.where`), unless the
        // `by` is the construct's around this expression (`outer_by`)
        if min == 0 && !self.outer_by && self.at_word(0, "by") {
            let head = self.no_struct;
            if head {
                let span = self.tok(0).span();
                self.report(|_| {
                    Diagnostic::new(
                        codes::PROOF_ENDS,
                        "in the head of `if`, `while`, `for` or `match`, `e by p` is in parentheses",
                        span,
                        "a proof in the head",
                    )
                    .help("write `(e by p)`")
                });
            }
            // in a head, the body's `{` comes next
            lhs = self.by_suffix(lhs, !head);
        }
        self.had_let = has_let;
        Some(lhs)
    }

    /// `by p` after `target`, the proof of its outermost operation
    /// (`ops.by`): `p` is a postfix expression, `_`, `compute` or `linear`.
    /// Nothing but `;`, `,` or a closing bracket follows it, where `ends`.
    fn by_suffix(&mut self, target: Closed, ends: bool) -> Closed {
        let m = self.open_before(target);
        self.bump(); // by
        self.proof_after_by();
        let done = self.close(m, ByExpr);
        if ends && !self.at_any(&[Semi, Comma, RParen, RBracket, RBrace, Eof]) {
            let span = self.tok(0).span();
            let found = self.found();
            self.report(|_| {
                Diagnostic::new(
                    codes::PROOF_ENDS,
                    format!("`e by p` ends the expression, but {found} follows it"),
                    span,
                    "after the proof",
                )
                .note("`by p` proves the outermost operation of the expression before it")
                .help("put `e by p` in parentheses to use its value: `(a + b by h) > c`")
            });
        }
        done
    }

    /// The proof or strategy after a `by` (`ops.by`): `_` or a postfix
    /// expression. A `by` after it is not its own: a `prove!` that is the
    /// proof takes none (`ops.by.where`).
    fn proof_after_by(&mut self) {
        if self.at_any(&[Minus, Bang, Star, Amp, DotDot, DotDotEq, Move, Pipe]) {
            self.expected("a proof after `by`: a name, a call, or a proof in parentheses");
        } else {
            self.with_outer_by(P::postfix_expr);
        }
    }

    /// The span of the operator of `tokens` tokens at the current token.
    fn op_span(&self, tokens: usize) -> Span {
        Span::new(self.tok(0).start, self.tok(tokens - 1).end)
    }

    /// A comparison, or a chain of them in one direction
    /// (`ops.compare.chain`): `a < b` is a `BinExpr`, and `0 <= i < n` one
    /// `ChainExpr` of its operands and operators in order. A chain that
    /// mixes `<` with `>`, or holds `!=` or `!==`, is reported, and read as
    /// a chain all the same.
    fn comparisons(&mut self, m: crate::parser::Open, first: Infix, min: u8) -> Closed {
        let mut ops: Vec<(Direction, Span)> = Vec::new();
        let mut op = first;
        loop {
            let span = self.op_span(op.tokens);
            let direction = self.direction();
            if let Some(&(earlier, earlier_span)) = ops.first() {
                let wrong = if direction == Direction::Unequal {
                    Some(span)
                } else if ops.len() == 1 && earlier == Direction::Unequal {
                    Some(earlier_span)
                } else {
                    let set = ops.iter().map(|(d, _)| *d).find(|d| d.ordered());
                    set.filter(|d| direction.ordered() && *d != direction)
                        .map(|_| span)
                };
                if let Some(at) = wrong {
                    let text = |s: Span| self.text[s.start as usize..s.end as usize].to_string();
                    let message = if self.text_at(at).starts_with('!') {
                        format!("`{}` does not chain", self.text_at(at))
                    } else {
                        let other = ops
                            .iter()
                            .find(|(d, _)| d.ordered() && *d != direction)
                            .map(|(_, s)| text(*s))
                            .unwrap_or_default();
                        format!("`{}` and `{}` cannot be in one chain", other, text(span))
                    };
                    let reading = ops
                        .iter()
                        .map(|(_, s)| text(*s))
                        .chain([text(span)])
                        .collect::<Vec<_>>();
                    self.report(|_| {
                        Diagnostic::new(codes::CHAINED_COMPARISON, message, at, "here")
                            .note("comparisons chain only in one direction: `<`, `<=` and `==`, or `>`, `>=` and `==`")
                            .help(format!(
                                "join the comparisons with `&&`: `a {} b && b {} c`",
                                reading[0], reading[1]
                            ))
                    });
                }
            }
            ops.push((direction, span));
            self.bump_n(op.tokens);
            self.expr_bp(op.right);
            match self.infix() {
                Some(next) if next.class == Class::Compare && next.left >= min => op = next,
                _ => break,
            }
        }
        self.close(m, if ops.len() == 1 { BinExpr } else { ChainExpr })
    }

    fn text_at(&self, s: Span) -> &str {
        &self.text[s.start as usize..s.end as usize]
    }

    /// The direction of the comparison at the current token.
    fn direction(&self) -> Direction {
        match self.nth(0) {
            Lt => Direction::Up,
            Gt => Direction::Down,
            EqEq | EqEqEq => Direction::Equal,
            _ => Direction::Unequal,
        }
    }

    fn prefix_expr(&mut self) -> Option<Closed> {
        let m = self.open();
        let kind = match self.nth(0) {
            Minus | Bang => {
                self.bump();
                self.expr_bp(PREFIX);
                PrefixExpr
            }
            // the value that it leads to, as `x.*` (`ops.deref.star`)
            Star => {
                self.bump();
                self.expr_bp(PREFIX);
                DerefExpr
            }
            Amp => {
                self.bump();
                self.eat(Mut);
                self.expr_bp(PREFIX);
                RefExpr
            }
            DotDot | DotDotEq => {
                // `..b`, and `..` alone
                self.bump();
                if self.at_expr_start() && !(self.no_struct && self.at(LBrace)) {
                    self.expr_bp(5);
                }
                RangeExpr
            }
            Move if self.direct_captures => {
                self.expected("a closure without a `move` prefix");
                self.closure();
                ClosureExpr
            }
            Move | Pipe => {
                self.closure();
                ClosureExpr
            }
            Forall | Exists => {
                self.bump();
                if self.at(Pipe) {
                    self.closure_params();
                } else {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            format!("expected `|` and the names bound, found {}", p.found()),
                            p.tok(0).span(),
                            "expected `|`",
                        )
                        .help("the names a quantifier binds are written between bars: `forall |i: Nat| i < n ==> p(i)`")
                    });
                    // what follows cannot be read without knowing the names
                    self.skip_until(|p| p.at(Semi));
                    return Some(self.close(m, QuantExpr));
                }
                self.expr();
                QuantExpr
            }
            Return => {
                self.bump();
                if self.at_expr_start() {
                    self.expr();
                }
                ReturnExpr
            }
            Break => {
                self.bump();
                if self.at(Hash) && matches!(self.nth(1), LParen | LBrace) {
                    // `break # (p)`: the loop's `gives` entries alone
                    // (`ops.loop.gives`); `break v # (p)` reads as the
                    // value with its entries
                    let w = self.open();
                    self.bump();
                    if self.at(LBrace) {
                        self.named_permissions(false);
                    } else {
                        self.args(Args);
                    }
                    self.close(w, WithPerms);
                } else if self.at_expr_start() && !(self.no_struct && self.at(LBrace)) {
                    self.expr();
                }
                BreakExpr
            }
            // `take K(..)`: the permission of that type, taken from the context
            Ident if self.at_word(0, "take") && self.nth(1) == Ident => {
                self.bump();
                self.expr_bp(PREFIX);
                TakeExpr
            }
            _ => {
                // not a prefix form: undo the node and parse a postfix chain
                self.abandon(m);
                return self.postfix_expr();
            }
        };
        Some(self.close(m, kind))
    }

    fn postfix_expr(&mut self) -> Option<Closed> {
        let mut lhs = self.atom()?;
        loop {
            let kind = match self.nth(0) {
                LParen => {
                    let m = self.open_before(lhs);
                    self.args(Args);
                    lhs = self.close(m, CallExpr);
                    continue;
                }
                LBracket => {
                    let m = self.open_before(lhs);
                    let open = self.tok(0);
                    self.bump();
                    self.expr_in_brackets();
                    if !self.eat(RBracket) {
                        self.unclosed(open, "the index");
                    }
                    (m, IndexExpr)
                }
                Dot => {
                    let m = self.open_before(lhs);
                    self.bump();
                    if self.at(Ident) {
                        self.bump();
                        if self.at(ColonColon) && self.nth(1) == Lt {
                            self.bump();
                            self.turbofish();
                        }
                        let generic = self.at(Lt) && self.try_generic_args(&[LParen]);
                        if generic || self.at(LParen) {
                            if self.at(LParen) {
                                self.args(Args);
                            }
                            (m, MethodCall)
                        } else {
                            (m, FieldExpr)
                        }
                    } else if self.at(Int) {
                        self.bump();
                        (m, FieldExpr)
                    } else if self.at(Dollar) {
                        self.splice();
                        (m, FieldExpr)
                    } else {
                        self.expected("the name of a field or method after `.`");
                        (m, FieldExpr)
                    }
                }
                // the place that the value leads to (`ops.deref`)
                DotStar => {
                    let m = self.open_before(lhs);
                    self.bump();
                    // `n.**m`: a step and a product, or two steps?
                    // (`syntax.lex.tokens`)
                    if self.at_any(&[Star, StarEq]) && self.tok(0).start == self.prev_end() {
                        self.report(|p| {
                            let end = p.prev_end();
                            Diagnostic::new(
                                codes::EXPECTED,
                                "write a space after `.*`",
                                p.tok(0).span(),
                                "touches the `.*` before it",
                            )
                            .fix(
                                "write a space",
                                Span::new(end, end),
                                " ",
                            )
                        });
                    }
                    (m, DerefExpr)
                }
                Question => {
                    let m = self.open_before(lhs);
                    self.bump();
                    (m, TryExpr)
                }
                // Proofs and permissions supplied to this call.
                Hash if matches!(self.nth(1), LParen | LBrace) => {
                    let m = self.open_before(lhs);
                    self.bump();
                    if self.at(LBrace) {
                        self.named_permissions(false);
                    } else {
                        self.args(Args);
                    }
                    (m, WithPerms)
                }
                // `Ctor(..) @ proof`: a proof of a proposition from its parts
                At => {
                    let m = self.open_before(lhs);
                    self.bump();
                    match self.nth(0) {
                        LParen => self.args(Args),
                        Ident | Underscore => self.bump(),
                        _ => self.expected("a proof after `@`"),
                    }
                    (m, WitnessExpr)
                }
                _ => break,
            };
            lhs = self.close(kind.0, kind.1);
        }
        Some(lhs)
    }

    /// `(a, b)` as arguments, with the current token the `(`.
    pub(crate) fn args(&mut self, kind: Kind) {
        self.list(RParen, kind, "the arguments", P::at_expr_start, P::expr);
    }

    fn named_permissions(&mut self, binding: bool) {
        self.list(
            RBrace,
            NamedPerms,
            "the named contract entries",
            |p| p.at(Ident),
            |p| {
                let entry = p.open();
                p.bump();
                p.expect(Colon, "`:` after the contract entry name");
                if binding {
                    if !p.eat(Ident) && !p.eat(Underscore) {
                        p.expected("a local name or `_` after `:`");
                    }
                } else {
                    p.expr();
                }
                p.close(entry, PermEntry);
            },
        );
    }

    /// `(e)`, with the current token the `(`.
    pub(crate) fn paren_expr(&mut self) {
        let m = self.open();
        let open = self.tok(0);
        self.bump();
        self.expr_in_brackets();
        if !self.eat(RParen) {
            self.unclosed(open, "the parentheses");
        }
        self.close(m, ParenExpr);
    }

    pub(crate) fn literal(&mut self) {
        let m = self.open();
        if self.eat(Minus) && !self.at_any(&[Int, Float]) {
            self.expected("a number after `-`");
        } else {
            self.bump();
        }
        self.close(m, Lit);
    }

    fn atom(&mut self) -> Option<Closed> {
        let m = self.open();
        let kind = match self.nth(0) {
            Int | Float | Str | Char | True | False => {
                self.bump();
                Lit
            }
            Underscore => {
                self.bump();
                Hole
            }
            FormatStart => {
                self.abandon(m);
                return Some(self.format_literal());
            }
            Ident if self.nth(1) == Bang => self.bang_form(),
            TemplateOpen => {
                self.abandon(m);
                return Some(self.template());
            }
            Dollar => {
                self.abandon(m);
                return Some(self.splice());
            }
            ColonColon if self.explicit_modules && self.nth(1) == Ident => {
                self.bump();
                return Some(self.path_expr(m));
            }
            Ident | SelfLower | SelfUpper => return Some(self.path_expr(m)),
            Lt => {
                self.qualified_path();
                QualifiedExpr
            }
            LParen => {
                // `()`, `(e)`, `(a, b)`, or `(h: c)`, a named condition
                // (`logic.facts.flow.named`); where one may stand is a
                // later stage's to check
                let open = self.tok(0);
                self.bump();
                let no_struct = self.enter_brackets();
                let mut kind = TupleExpr;
                if matches!(self.nth(0), Ident | Underscore) && self.nth(1) == Colon {
                    self.bump_n(2);
                    self.expr();
                    kind = NamedCond;
                } else if !self.at(RParen) {
                    let mut run = self.element_entry();
                    kind = if run || self.at(Comma) {
                        TupleExpr
                    } else {
                        ParenExpr
                    };
                    while self.eat(Comma) || run {
                        if !self.at_expr_start() {
                            break;
                        }
                        run = self.element_entry();
                    }
                }
                if !self.eat(RParen) {
                    if self.at_expr_start() {
                        self.expect_after(Comma, "between the parts of a tuple");
                    }
                    self.unclosed(open, "the parentheses");
                }
                self.leave_brackets(no_struct);
                kind
            }
            LBracket if self.direct_captures && self.capture_header() => {
                self.list(
                    RBracket,
                    CaptureList,
                    "the list of capture names",
                    |p| p.at_any(&[Amp, Mut, SelfLower]) || p.at_type_start(),
                    Self::capture,
                );
                // the names of the method's parameters (`fn.closure.generics`)
                if self.at(Lt) {
                    self.generics();
                }
                self.closure();
                ClosureExpr
            }
            LBracket => {
                // `[a, b]` or `[a; n]`
                let open = self.tok(0);
                self.bump();
                let no_struct = self.enter_brackets();
                let mut kind = ArrayExpr;
                if !self.at(RBracket) {
                    let mut run = self.element_entry();
                    if !run && self.eat(Semi) {
                        self.expr();
                        kind = RepeatExpr;
                    } else {
                        while self.eat(Comma) || run {
                            if !self.at_expr_start() {
                                break;
                            }
                            run = self.element_entry();
                        }
                    }
                }
                if !self.eat(RBracket) {
                    self.unclosed(open, "the array");
                }
                self.leave_brackets(no_struct);
                kind
            }
            LBrace => {
                self.abandon(m);
                return Some(self.block());
            }
            If => {
                self.if_expr();
                IfExpr
            }
            Match => {
                self.match_expr(false);
                MatchExpr
            }
            While => {
                self.bump();
                // `while h: c` names the condition (`ops.loop.named`), and
                // `while h: let p = e` the fact of its `let`
                // (`ops.match.named.let`)
                if self.at(Ident) && self.nth(1) == Colon {
                    self.bump_n(2);
                }
                self.condition();
                self.loop_gives();
                self.body("the body of the loop");
                self.loop_else();
                WhileExpr
            }
            Loop => {
                self.bump();
                self.loop_gives();
                self.body("the body of the loop");
                if self.at(Else) {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "a `loop` has no exit where a condition is false, so it takes no `else`",
                            p.tok(0).span(),
                            "an `else` after a `loop`",
                        )
                        .help("give the value with `break`, or loop with `while` or `for`")
                    });
                    self.loop_else();
                }
                LoopExpr
            }
            For => {
                self.bump();
                self.pat_top();
                // `for x # (st) in ..` names each step's proof
                // (`ops.for.place`)
                if self.eat(Hash) {
                    self.entry_names();
                }
                self.expect(In, "`in` and what to go through");
                self.head_expr();
                self.loop_gives();
                self.body("the body of the loop");
                self.loop_else();
                ForExpr
            }
            // `try { body }`: the local destination of the `?`s in it
            // (`ops.try.block`)
            Try => {
                self.bump();
                self.body("the body of the try block");
                TryBlockExpr
            }
            // `asm x86_64 [rax = x] { .. }` (`syntax.asm`)
            Asm => {
                self.bump();
                self.expect(
                    Ident,
                    "the architecture that the `asm` block is for, such as `x86_64`",
                );
                if self.at(LBracket) {
                    self.list(
                        RBracket,
                        AsmInputs,
                        "the inputs of the `asm` block",
                        |p| p.at(Ident),
                        |p| {
                            let input = p.open();
                            p.bump();
                            p.expect(Eq, "`=` and the value that the register starts with");
                            p.expr();
                            p.close(input, AsmInput);
                        },
                    );
                }
                self.body("the instructions of the `asm` block");
                AsmExpr
            }
            Using => {
                self.using_head();
                if self.at(Semi) {
                    self.report(|p| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "a `using` has a body: the scope lasts for its block",
                            p.tok(0).span(),
                            "expected `{` and the body",
                        )
                        .help("write `using scope as pattern { .. }` around the statements that need it")
                    });
                } else {
                    self.body("the body of the scope");
                }
                UsingExpr
            }
            Continue => {
                self.bump();
                ContinueExpr
            }
            Unfold => {
                self.bump();
                self.expect(Bang, "`!` in the proof expression `unfold!(call)`");
                self.expect(LParen, "`(` and the logical call to unfold");
                self.expr();
                self.expect(RParen, "`)` after the logical call");
                UnfoldExpr
            }
            Prove => {
                self.bump();
                self.eat(Bang);
                if self.at(LParen) {
                    self.paren_expr();
                } else {
                    self.expected("`(` and the proposition to prove");
                }
                // a `prove!` that is a proof after `by` leaves the `by`
                // after it to that construct (`ops.by.where`)
                if !self.outer_by && self.at_word(0, "by") {
                    self.bump();
                    self.expr_bp(0);
                }
                ProveExpr
            }
            _ => {
                self.abandon(m);
                self.expected("an expression");
                return None;
            }
        };
        Some(self.close(m, kind))
    }

    /// `(predicate)` of `cfg!`, with the current token the `(`.
    pub(crate) fn cfg_arguments(&mut self) {
        self.bump();
        let start = self.prev_end();
        let mut end = start;
        let mut depth = 1;
        while depth > 0 && !self.at(Eof) {
            match self.nth(0) {
                LParen => depth += 1,
                RParen => {
                    depth -= 1;
                    end = self.tok(0).start;
                }
                _ => {}
            }
            self.bump();
        }
        if depth > 0 {
            self.expected("`)` after the configuration predicate");
        } else if let Err(message) =
            crate::configuration::parse_cfg_arguments(&self.text[start as usize..end as usize])
        {
            self.report(|_| {
                Diagnostic::new(
                    codes::BAD_CONFIGURATION,
                    message,
                    Span::new(start, end),
                    "invalid configuration predicate",
                )
            });
        }
    }

    /// `using [<K>] HEAD [as PAT]`, up to the body (`ops.using`).
    fn using_head(&mut self) {
        self.bump();
        // `<K>`: the key's names. A `<` that does not close after a
        // pattern starts a qualified path in the head.
        if self.at(Lt) {
            let saved = self.save();
            let key = self.open();
            self.bump();
            self.pat();
            if self.errors_since(&saved) || !self.eat(Gt) {
                self.restore(saved);
            } else {
                self.close(key, UsingKey);
            }
        }
        // `=` and a top-level `as` end the head (`ops.using.as`)
        let before = (self.no_struct, self.no_cast);
        (self.no_struct, self.no_cast) = (true, true);
        let named = self.tok(0).start;
        self.expr_bp(3);
        if self.at(Eq) {
            // The old statement `using s = scope;`: the `=` is the error,
            // reported before the scope is read, so that an error in the
            // scope comes second; where the scope reads cleanly, suggest
            // the block with the same scope and name (`ops.using.as`).
            let name = Span::new(named, self.prev_end());
            let eq = self.tok(0).span();
            let reported = self.diags.len();
            self.report(|_| {
                Diagnostic::new(
                    codes::EXPECTED,
                    "a `using` names what it enters with `as`, after the scope",
                    eq,
                    "not `=`",
                )
            });
            self.bump();
            let saved = self.save();
            let scope = self.tok(0).start;
            self.expr();
            let scope = Span::new(scope, self.prev_end());
            if self.diags.len() > reported && !self.errors_since(&saved) {
                let help = format!(
                    "write `using {} as {} {{ .. }}`",
                    self.text_at(scope),
                    self.text_at(name)
                );
                let d = self.diags.remove(reported);
                self.diags.insert(reported, d.help(help));
            }
        } else if self.eat(As) {
            self.pat();
        }
        (self.no_struct, self.no_cast) = before;
    }

    /// After `#`: the names of the permissions and proofs a call (or a
    /// loop, or each step of one) gives (`fn.contract.explicit`).
    fn entry_names(&mut self) {
        let b = self.open();
        if self.at(LBrace) {
            self.named_permissions(true);
        } else if self.at(LParen) {
            self.list_here(
                RParen,
                "the names",
                |p| p.at_any(&[Ident, Underscore]) || (p.at(Mut) && p.nth(1) == Ident),
                |p| {
                    // `mut r`: a name its scope may lend by `&mut`
                    if p.at(Mut) {
                        p.bump();
                    }
                    p.bump();
                },
            );
        } else if self.at(Mut) && self.nth(1) == Ident {
            self.bump();
            self.bump();
        } else if !self.eat(Ident) && !self.eat(Underscore) {
            self.expected("a name, or names in parentheses, after `#`");
        }
        self.close(b, PermBinds);
    }

    /// A loop's `gives(..)` before its body (`ops.loop.gives`).
    fn loop_gives(&mut self) {
        if self.at_word(0, "gives") && self.nth(1) == LParen {
            self.contract();
        }
    }

    /// The `else` block of `while` or `for`: the code of the exit where
    /// the condition is false (`ops.loop.gives`).
    fn loop_else(&mut self) {
        if self.eat(Else) {
            self.body("the code of the loop's exit");
        }
    }

    fn body(&mut self, what: &str) {
        if self.at(LBrace) {
            self.block();
        } else {
            self.report(|p| {
                Diagnostic::new(
                    codes::EXPECTED,
                    format!("expected `{{` and {what}, found {}", p.found()),
                    p.tok(0).span(),
                    "expected `{`",
                )
                .note("a body is always in braces, and a condition needs no parentheses: `if x > 0 { .. }`")
            });
        }
    }

    /// `if c { a } else { b }`, and `if h: c` that names the proof of its
    /// test (`ops.match.named`, `ops.match.named.let`).
    fn if_expr(&mut self) {
        self.bump();
        let named = (self.at(Ident) && self.nth(1) == Colon).then(|| self.op_span(2));
        if named.is_some() {
            self.bump_n(2);
        }
        self.condition();
        self.body("what to do when it holds");
        if self.eat(Else) {
            if self.at(If) {
                let m = self.open();
                self.if_expr();
                self.close(m, IfExpr);
            } else {
                self.body("what to do otherwise");
            }
        }
    }

    /// A whole-expression `$match` has an ordinary scrutinee, patterns
    /// and guards. Only the values produced by its arms are templates.
    pub(crate) fn match_expr(&mut self, filling: bool) {
        self.bump();
        self.head_expr();
        if !self.at(LBrace) {
            self.expected("`{` and the arms of the match");
            return;
        }
        let open = self.tok(0);
        self.bump();
        let no_struct = self.enter_brackets();
        self.match_entries(open, filling);
        self.leave_brackets(no_struct);
    }

    // A hole followed by an arrow or a guard supplies a pattern. A
    // whole arm sequence includes its own separators. Look past the
    // operand without parsing it twice, even for nested calls.
    fn arm_sequence_hole(&mut self) -> bool {
        use crate::parser::{GenericTables, NO_PAIR};
        let next = match self.nth(1) {
            Ident => self.nth(2),
            LParen => {
                let toks = self.toks;
                let tables = self.generic.get_or_insert_with(|| GenericTables::new(toks));
                let close = tables.pairs[self.pos + 1];
                if close == NO_PAIR {
                    return false;
                }
                toks[close as usize + 1].kind
            }
            _ => return false,
        };
        !matches!(next, If | FatArrow | Arrow | Pipe | At | DotDot | DotDotEq)
    }

    pub(crate) fn match_entries(&mut self, open: Tok, filling: bool) {
        let template = open.kind == TemplateOpen;
        let end = if template { TemplateClose } else { RBrace };
        loop {
            if self.at(end) {
                if !template {
                    self.bump();
                }
                break;
            }
            if self.in_quote && !filling && self.at(Dollar) && self.arm_sequence_hole() {
                self.splice();
                continue;
            }
            if !self.at_pat_start() && !self.at_attribute() {
                if template {
                    self.expected("a match arm in this template");
                    self.skip_until(|p| p.at(TemplateClose));
                    break;
                }
                if self.at(Eof) || self.at_any(ITEM_START) {
                    self.unclosed(open, "the match");
                    break;
                }
                self.expected("an arm of the match, as `pattern => value`");
                self.skip();
                continue;
            }
            let m = self.open();
            let trouble = self.trouble;
            self.attributes();
            // Only the arm head admits a named proof. Paths use a single
            // ColonColon token, and field-pattern colons are nested in braces.
            if self.at(Ident) && self.nth(1) == Colon {
                self.bump_n(2);
            }
            self.pat_top();
            if self.eat(If) {
                self.expr();
            }
            let mut block_like = false;
            if self.at(Arrow) {
                // `->` is for the result of a function; an arm has `=>`
                let (trouble, span) = (self.trouble, self.tok(0).span());
                self.report(|_| {
                    Diagnostic::new(
                        codes::EXPECTED,
                        "expected `=>` and the arm's value, found `->`",
                        span,
                        "expected `=>`",
                    )
                    .fix("write `=>`", span, "=>")
                });
                self.bump();
                block_like = self.at(LBrace);
                if filling {
                    self.fill_value();
                } else {
                    self.expr();
                }
                // the arm is whole but for the arrow: nothing to pass over
                if self.trouble == trouble + 1 {
                    self.trouble = trouble;
                }
                self.close(m, MatchArm);
                if !self.eat(Comma) && !self.at(end) && !block_like && self.at_pat_start() {
                    self.expect_after(Comma, "after the arm");
                }
                continue;
            }
            if self.expect(FatArrow, "`=>` and the arm's value") {
                block_like = self.at(LBrace);
                if filling {
                    self.fill_value();
                } else {
                    self.expr();
                }
            }
            self.close(m, MatchArm);
            if self.trouble > trouble {
                // the rest of a broken arm says nothing new
                self.skip_until(|p| p.at(Comma) || p.at(end));
            }
            if !self.eat(Comma) && !self.at(end) && !block_like && self.at_pat_start() {
                self.expect_after(Comma, "after the arm");
            }
        }
    }

    /// An entry of a capture list (`syntax.capture.entry`): a mode, and
    /// `self` or a type. A single name parses as a type also where it is a
    /// local's; resolution tells the two apart (`fn.capture.entry`).
    fn capture(&mut self) {
        let entry = self.open();
        let borrows = self.eat(Amp);
        self.eat(Mut);
        // `&*x` borrows what the borrow `x` leads to
        if borrows {
            self.eat(Star);
        }
        if self.at(SelfLower) {
            self.bump();
        } else if self.at_type_start() {
            self.ty();
        } else {
            self.expected("a name or a type");
        }
        self.close(entry, Capture);
    }

    // Commit only after a complete parameter header. Checking the entries
    // afterwards lets us diagnose invalid captures rather than parse them
    // as array elements. Skip nested bracket groups with the parser's table.
    fn capture_header(&mut self) -> bool {
        use crate::parser::{GenericTables, NO_PAIR};
        let toks = self.toks;
        let tables = self.generic.get_or_insert_with(|| GenericTables::new(toks));
        let close = tables.pairs[self.pos];
        if close == NO_PAIR || !matches!(toks[close as usize + 1].kind, Pipe | Lt) {
            return false;
        }
        let before = self.save();
        self.pos = close as usize + 1;
        if self.at(Lt) {
            self.generics();
            if self.errors_since(&before) || !self.at(Pipe) {
                self.restore(before);
                return false;
            }
        }
        self.closure_params();
        let complete = !self.errors_since(&before);
        self.restore(before);
        complete
    }

    /// `move |x, y: T| -> R body`, or `|x| needs(&A) { .. }`
    fn closure(&mut self) {
        self.eat(Move);
        if self.at(Pipe) {
            self.closure_params();
        } else {
            self.expected("`|` and the closure's parameters");
        }
        if self.eat(Arrow) {
            self.ty_no_arrow();
        }
        if self.at_closure_needs() {
            self.contract();
            if self.at(LBrace) {
                self.block();
                return;
            }
        }
        self.expr();
    }

    /// Whether the current token is the word that begins a closure's
    /// `needs(..)` (`syntax.closure.needs`). The word stays an ordinary
    /// name: it begins the list only where the body's `{` follows the list,
    /// and where that `{` cannot begin the block of a `match` or an `if`.
    fn at_closure_needs(&mut self) -> bool {
        use crate::parser::{GenericTables, NO_PAIR};
        if self.no_struct || !self.at_word(0, "needs") || self.nth(1) != LParen {
            return false;
        }
        let toks = self.toks;
        let tables = self.generic.get_or_insert_with(|| GenericTables::new(toks));
        let close = tables.pairs[self.pos + 1];
        close != NO_PAIR && toks[close as usize + 1].kind == LBrace
    }

    /// `|x, y: T|`, with the current token the first `|`.
    fn closure_params(&mut self) {
        self.list(
            Pipe,
            Params,
            "the parameters",
            |p| p.at_pat_start() || p.at_attribute(),
            |p| {
                let m = p.open();
                p.attributes();
                p.pat();
                if p.eat(Colon) {
                    p.ty();
                }
                p.close(m, ClosureParam);
            },
        );
    }

    /// A path, then perhaps the fields of a struct literal.
    fn path_expr(&mut self, m: crate::parser::Open) -> Closed {
        loop {
            let seg = self.open();
            self.bump();
            if self.at(Lt) {
                self.try_generic_args(&[LParen, ColonColon]);
            }
            self.close(seg, PathSeg);
            if !self.at(ColonColon) {
                break;
            }
            match self.nth(1) {
                Ident | SelfUpper | Lt => {}
                Prove if self.nth(2) == Bang => {}
                _ => break,
            }
            self.bump();
            if self.at(Lt) {
                self.turbofish();
                self.generic_args();
                if !self.eat(ColonColon) {
                    break;
                }
            }
            if self.nth(1) == Bang && crate::builtin::is_builtin(self.text_of(0)) {
                let message = format!(
                    "the built-in form `{}!` cannot be qualified",
                    self.text_of(0)
                );
                self.report(|p| {
                    Diagnostic::new(
                        codes::EXPECTED,
                        message,
                        p.tok(0).span(),
                        "the bang form is a bare name",
                    )
                });
                self.bump_n(2);
                if self.at(LParen) {
                    self.paren_expr();
                }
                return self.close(m, Error);
            }
            if !self.at_any(&[Ident, SelfUpper]) {
                self.expected("a name");
                break;
            }
        }
        let path = self.close(m, PathExpr);
        // `Name { field: value }` and `Name {}`; in the head of an `if` and
        // the like the `{` opens the body instead
        let fields = !self.no_struct
            && self.at(LBrace)
            && (self.nth(1) == RBrace
                || (self.nth(1) == Hash && self.nth(2) == LBracket)
                || (self.in_quote && self.nth(1) == Dollar)
                || (self.nth(1) == Ident && matches!(self.nth(2), Colon | Comma | RBrace)));
        if !fields {
            return path;
        }
        let m = self.open_before(path);
        self.data_list(FieldInit);
        self.close(m, StructExpr)
    }

    /// At a `<` after a name in an expression: take it as type arguments if
    /// it reads as type arguments and one of `after` follows the `>`, as in
    /// `size_of<T>()`. Otherwise it is a comparison, and nothing is taken.
    fn try_generic_args(&mut self, after: &[Kind]) -> bool {
        use crate::parser::{GenericTables, SCAN_AT, SCAN_UNKNOWN};
        let toks = self.toks;
        let tables = self.generic.get_or_insert_with(|| GenericTables::new(toks));
        let pos = self.pos;
        let mut scan = tables.scan[pos];
        if scan == SCAN_UNKNOWN {
            scan = Self::scan_generic_args(toks, tables, pos);
        }
        // the scan finds where the arguments could close; they are tried
        // only if one of `after` follows there
        let follows = scan >= SCAN_AT
            && toks
                .get((scan - SCAN_AT) as usize + 1)
                .is_some_and(|t| after.contains(&t.kind));
        let bit = 1u8 << u8::from(after.contains(&ColonColon));
        if !follows || tables.failed[pos] & bit != 0 {
            return false;
        }
        let saved = self.save();
        self.generic_args();
        if self.errors_since(&saved) || !self.at_any(after) {
            self.restore(saved);
            // inside the brackets the outer state is set aside, so the
            // outcome depends on the position alone
            if let Some(tables) = self.generic.as_mut() {
                tables.failed[pos] |= bit;
            }
            return false;
        }
        true
    }

    /// Where the `>` is that could close type arguments opened by this
    /// `<`, or `None` if the tokens cannot be type arguments. The scan
    /// steps over each bracketed group at once and stops at the first token
    /// that no type argument holds outside brackets there, such as a name
    /// right after a name, `&` after a name, `+`, `==` or `;`. Every list
    /// `generic_args` takes without error passes, so the scan only spares
    /// tries that would fail.
    ///
    /// The scan from a `<` inside the one scanned is recorded for that
    /// `<` too, so no token outside a group is scanned twice and the parse
    /// stays linear however the `<` are arranged. The record is not always
    /// what a scan from that `<` would find, because the outer scan may be
    /// between a closure type's bars: in `|y: b<c + d>(e)` it accepts the
    /// inner `<`, which a fresh scan rejects at `+`. A recorded success
    /// costs one failed try. A recorded failure is still right: the outer
    /// scan fails inside the inner list only at a bar after a token that
    /// ends a type, outside the bars it counts, and such a bar makes the
    /// inner list invalid too. So the recorded successes cover every list
    /// `generic_args` takes.
    fn scan_generic_args(
        toks: &[Tok],
        tables: &mut crate::parser::GenericTables,
        start: usize,
    ) -> u32 {
        use crate::parser::{NO_PAIR, SCAN_AT, SCAN_NONE};
        let mut open: Vec<usize> = Vec::new();
        // whether the tokens so far end a type, so that only what may
        // follow a type can come next; after `|`, which opens or closes the
        // parameters of a closure type, either may come
        let mut ended = Some(false);
        // how many closure-type bars are open
        let mut bars = 0usize;
        let mut i = start;
        while let Some(t) = toks.get(i) {
            let ok = match t.kind {
                Lt => {
                    open.push(i);
                    ended = Some(false);
                    true
                }
                Gt => match open.pop() {
                    Some(at) => {
                        tables.scan[at] = i as u32 + SCAN_AT;
                        ended = Some(true);
                        if open.is_empty() {
                            break;
                        }
                        true
                    }
                    None => false,
                },
                LParen | LBracket | LBrace => {
                    let pair = tables.pairs[i];
                    let after_hash = i > 0 && toks[i - 1].kind == Hash;
                    // a type may take value arguments, `P(a, b)`, but no
                    // `[` or `{` after it
                    if pair == NO_PAIR || (ended == Some(true) && t.kind != LParen) {
                        false
                    } else {
                        i = pair as usize;
                        // an attribute comes before the type it marks
                        ended = Some(!after_hash);
                        true
                    }
                }
                Comma | ColonColon | Arrow | As | Colon => {
                    let ok = ended != Some(false) || t.kind == ColonColon;
                    ended = Some(false);
                    ok
                }
                // a bar right after a type, with no bars open, begins no
                // type: `a < b | c`
                Pipe if bars == 0 && ended == Some(true) => false,
                Pipe => {
                    // a bar after something that ended, or right after
                    // another bar, closes; otherwise it opens
                    if ended != Some(false) && bars > 0 {
                        bars -= 1;
                    } else {
                        bars += 1;
                    }
                    ended = None;
                    true
                }
                // between a closure type's bars an entry may be bounds,
                // `S: A + ?B`, and a bound's trait may fix an associated
                // type, `A<N = U>` (`syntax.any.type`)
                Plus | Eq if bars > 0 => {
                    let ok = ended != Some(false);
                    ended = Some(false);
                    ok
                }
                // `!A` is a bound there; any other `!` is the type `!`
                Bang if bars > 0
                    && matches!(
                        toks.get(i + 1).map(|t| t.kind),
                        Some(Ident | SelfUpper | ColonColon)
                    ) =>
                {
                    let ok = ended != Some(true);
                    ended = Some(false);
                    ok
                }
                Question if bars > 0 => {
                    let ok = ended != Some(true);
                    ended = Some(false);
                    ok
                }
                Ident | SelfUpper | SelfLower | Int | Float | Str | Char | True | False | Bang => {
                    let ok = ended != Some(true);
                    ended = Some(true);
                    ok
                }
                Amp | Mut | At | Fn | Extern | Hash | Prove | Minus => {
                    let ok = ended != Some(true);
                    ended = Some(false);
                    ok
                }
                _ => false,
            };
            if !ok {
                break;
            }
            i += 1;
        }
        // what is still open cannot close before the scan stopped
        for at in open {
            tables.scan[at] = SCAN_NONE;
        }
        tables.scan[start]
    }

    /// `{ statements }`, with the current token the `{`.
    pub(crate) fn block(&mut self) -> Closed {
        let mark = self.macro_locals.mark();
        let m = self.open();
        let open = self.tok(0);
        self.bump();
        let no_struct = self.enter_brackets();
        loop {
            if self.eat(RBrace) {
                break;
            }
            if self.at(Eof) {
                self.unclosed(open, "the block");
                break;
            }
            let (before, trouble) = (self.pos, self.trouble);
            self.stmt();
            if self.trouble > trouble && self.pos > before {
                // the rest of a broken statement says nothing new
                let ended = matches!(self.tok_before().kind, Semi | RBrace);
                if !ended {
                    self.skip_until(|p| {
                        p.at(Semi)
                            || p.at_item_in_block()
                            || p.at_any(&[
                                Let, Return, If, While, For, Loop, Match, Using, OldRewrite,
                            ])
                    });
                    self.eat(Semi);
                }
                continue;
            }
            if self.pos == before {
                // Nothing here starts a statement. Report it once and pass
                // over what follows up to something that could.
                if self.at_any(&[RParen, RBracket]) {
                    self.stray_closer();
                    continue;
                }
                self.expected("a statement or `}`");
                let e = self.open();
                while !self.at_any(&[RBrace, Semi, Eof])
                    && (self.pos == before || !self.at_stmt_start())
                {
                    self.bump();
                }
                self.eat(Semi);
                self.close(e, Error);
            }
        }
        self.leave_brackets(no_struct);
        self.macro_locals.restore(mark);
        self.close(m, Block)
    }

    // A statement quote has the same local scope as a block. Keep the
    // backquotes on TemplateExpr. No synthetic tokens or source offsets.
    pub(crate) fn statement_template(&mut self) {
        let mark = self.macro_locals.mark();
        let body = self.open();
        while !self.at_any(&[TemplateClose, Eof]) {
            let before = self.pos;
            self.stmt();
            if self.pos == before {
                self.expected("a statement in the template");
                self.skip_until(|p| p.at(TemplateClose));
                break;
            }
        }
        self.macro_locals.restore(mark);
        self.close(body, Block);
    }

    /// `rewrite t => u by p;`, a statement Proverb no longer has
    /// (`syntax.lex.rewrite`): reported with the step of a strategy that
    /// does its work, and passed over up to its `;`.
    fn old_rewrite(&mut self) {
        let at = self.pos;
        self.bump();
        let side = self.pos;
        self.skip_until(|p| p.at_any(&[Semi, Let, Return, OldRewrite]));
        let step = match self.unfolded_in(side, self.pos) {
            Some(name) => format!("g.open(names!({name}))"),
            None => "g.substitute()".into(),
        };
        self.report_at(at, |p| {
            Diagnostic::new(
                codes::OLD_SPELLING,
                format!("`rewrite` is no longer a statement: use `{step}`"),
                p.tok(0).span(),
                "not written so",
            )
            .note(format!(
                "a strategy replaces equals in what it proves: `prove!(_) by |g: Goal| {step}.check()`"
            ))
            .help("`g.learn(names!(..))` replaces them in the facts, and `g.search(names!(..))` in both")
        });
    }

    /// The function that the first `unfold!(f(..))` between two tokens
    /// opens, as `names!` takes it: its path with no type arguments. The
    /// type of a method's receiver is not known here, so that is `..`.
    fn unfolded_in(&self, from: usize, to: usize) -> Option<String> {
        let toks = &self.toks[from..to];
        let closed = |open: usize| {
            let mut depth = 0usize;
            toks[open..].iter().position(|t| {
                match t.kind {
                    Lt => depth += 1,
                    Gt => depth -= 1,
                    _ => {}
                }
                depth == 0
            })
        };
        let mut at = toks
            .windows(3)
            .position(|w| [w[0].kind, w[1].kind, w[2].kind] == [Unfold, Bang, LParen])?
            + 3;
        let mut path = String::new();
        // `<T as Tr>::f`: the brackets are part of the path
        if toks.get(at)?.kind == Lt {
            let end = at + closed(at)?;
            path += &self.text[toks[at].start as usize..toks[end].end as usize];
            at = end + 1;
        }
        loop {
            let t = toks.get(at)?;
            match t.kind {
                Ident | SelfUpper | ColonColon => {
                    path += &self.text[t.start as usize..t.end as usize];
                }
                Lt => at += closed(at)?,
                LParen => return Some(path),
                _ => return Some("..".into()),
            }
            at += 1;
        }
    }

    fn at_stmt_start(&self) -> bool {
        self.at_any(&[Let, OldRewrite])
            || (self.at(Ident) && self.nth(1) == Colon && self.nth(2) == Let)
            || self.at_item_in_block()
            || self.at_expr_start()
    }

    fn stmt(&mut self) {
        if self.eat(Semi) {
            return;
        }
        if self.at_item_in_block() || self.attribute_precedes_item() {
            self.item(false);
            return;
        }
        let m = self.open();
        let attributed = self.at_attribute();
        self.attributes();
        // `h: let p = e else { .. };` names the fact of the `let`
        // (`ops.match.named.let`)
        let named =
            (self.at(Ident) && self.nth(1) == Colon && self.nth(2) == Let).then(|| self.op_span(2));
        if named.is_some() {
            self.bump_n(2);
        }
        // A quote followed by a semicolon is a discarded expression.
        // It cannot inherit the function's result category. Skip paired
        // tokens on recovery so a nested splice cannot end it early.
        if self.macro_result.is_some() && self.at(TemplateOpen) {
            use crate::parser::{GenericTables, NO_PAIR};
            let tables = self
                .generic
                .get_or_insert_with(|| GenericTables::new(self.toks));
            let end = tables.pairs[self.pos];
            if end != NO_PAIR && self.toks[end as usize + 1].kind == Semi {
                self.report(|p| {
                    Diagnostic::new(
                        codes::EXPECTED,
                        "a template here needs a written type",
                        p.tok(0).span(),
                        "a discarded expression has no expected template type",
                    )
                    .help("bind the template with a typed `let`")
                });
                self.bump_n(end as usize + 2 - self.pos);
                self.close(m, Error);
                return;
            }
        }
        match self.nth(0) {
            Let => {
                self.bump();
                let start = self.pos;
                // The lexer emits Dollar only directly inside a template.
                // The splice is an expression of the macro and binds no
                // source name in either the template or the caller.
                if self.at(Dollar) || (self.at(Mut) && self.nth(1) == Dollar) {
                    let pat = self.open();
                    self.eat(Mut);
                    self.splice();
                    self.close(pat, IdentPat);
                } else {
                    self.pat_top();
                }
                let end = self.pos;
                if self.eat(Hash) {
                    self.entry_names();
                }
                let mut category = None;
                if self.eat(Colon) {
                    category = self.written_result();
                    self.ty();
                }
                if self.eat(Eq) {
                    // A typed local supplies the category while reading
                    // its initializer, even in a helper returning a tuple.
                    let outer = self.macro_result;
                    self.macro_result = category.or(outer);
                    self.expr();
                    self.macro_result = outer;
                    // `let p = e else { .. };` (`ops.match.let-else`)
                    if self.at(Else) {
                        if self.pos > 0 && self.tok_before().kind == RBrace {
                            self.report(|p| {
                                Diagnostic::new(
                                    codes::EXPECTED,
                                    "the value of a `let .. else` cannot end with `}`",
                                    p.tok(0).span(),
                                    "read as the `else` of what comes before",
                                )
                                .help("put the value in parentheses")
                            });
                        }
                        self.bump();
                        self.body("what to do when the pattern does not match");
                    } else if let Some(span) = named {
                        self.report(|_| {
                            Diagnostic::new(
                                codes::EXPECTED,
                                "only a `let .. else` can be named",
                                span,
                                "a name for a `let` with no `else`",
                            )
                            .help("remove the name")
                        });
                    }
                } else if let Some(span) = named {
                    self.report(|_| {
                        Diagnostic::new(
                            codes::EXPECTED,
                            "only a `let .. else` can be named",
                            span,
                            "a name for a `let` with no value",
                        )
                        .help("remove the name")
                    });
                }
                // A shadowing binding is in scope after the initializer
                // and the optional diverging else block.
                if category.is_some() || self.macro_locals.mark() != 0 {
                    let i = start + usize::from(self.toks[start].kind == Mut);
                    if i + 1 == end && self.toks[i].kind == Ident {
                        let t = self.toks[i];
                        self.macro_locals
                            .bind(&self.text[t.start as usize..t.end as usize], category);
                    }
                }
                self.end_of_stmt("after a `let`");
                self.close(m, LetStmt);
            }
            OldRewrite => {
                self.old_rewrite();
                self.eat(Semi);
                self.close(m, Error);
            }
            Dollar if self.in_quote && matches!(self.nth(1), If | Match) => {
                // In a block a fill can also lead a larger expression.
                // Only the standalone fill ends at its closing brace.
                self.statement_fill = self.nth(1) == If;
                let root = self.expr_bp(0);
                self.statement_fill = false;
                if !self.eat(Semi) && !self.at(RBrace) && !root.is_some_and(|c| self.is_splice(c)) {
                    self.end_of_stmt("after a statement");
                }
                self.close(m, ExprStmt);
            }
            // A repetition fills a list of statements. Its body is a
            // template, and the loop header runs when building code.
            Dollar if self.in_quote && self.nth(1) == For => {
                let splice = self.open();
                let fill = self.open();
                self.bump_n(2);
                self.pat_top();
                self.expect(In, "`in` and what to go through");
                self.head_expr();
                let branch = self.open();
                self.body("the statements to repeat");
                self.close(branch, TemplateExpr);
                self.close(fill, ForExpr);
                self.close(splice, Splice);
                self.close(m, ExprStmt);
            }
            // A sequence owns its separators. A splice at the start of
            // a larger expression still obeys the ordinary statement rule.
            // Check the splice's actual category after name resolution.
            Dollar if self.in_quote => {
                let expr = self.expr_bp(0);
                if !self.eat(Semi) && !self.at(RBrace) && !expr.is_some_and(|c| self.is_splice(c)) {
                    self.end_of_stmt("after a statement");
                }
                self.close(m, ExprStmt);
            }
            _ if self.at_expr_start() => {
                let block_like = self.at_block_like();
                if block_like {
                    self.atom();
                } else {
                    self.expr();
                }
                if !self.eat(Semi) && !self.at(RBrace) && !block_like {
                    self.end_of_stmt("after a statement");
                }
                self.close(m, ExprStmt);
            }
            _ if attributed => {
                // attributes with no statement after them
                self.expected("a statement after the attributes");
                self.close(m, Error);
            }
            _ => self.abandon(m),
        }
    }

    /// The `;` that ends a statement. The last expression of a block is its
    /// value and has none.
    fn end_of_stmt(&mut self, what: &str) {
        if self.eat(Semi) {
            return;
        }
        self.report(|p| {
            let here = Span::at(p.prev_end());
            Diagnostic::new(
                codes::MISSING_SEMI,
                format!("expected `;` {what}, found {}", p.found()),
                here,
                "`;` belongs here",
            )
            .fix("add `;`", here, ";")
        });
    }
}
