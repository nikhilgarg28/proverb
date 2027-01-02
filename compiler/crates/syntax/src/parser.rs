//! The machinery of the parser: reading tokens, recording what was built,
//! and reporting errors. The grammar is in `items`, `types`, `pats` and
//! `exprs`.
//!
//! The parser never stops and never fails. It always produces a tree with
//! every token in it; what it could not place is inside `Error` nodes, and
//! each mistake is reported once.

use crate::codes;
use crate::diag::{Diagnostic, Span};
use crate::kind::Kind;
use crate::lex::Tok;
use crate::tree::{Elem, Tree};

enum Event {
    /// A node starts. If `parent` is not zero, the node that starts that
    /// many events later is this node's parent: it was opened after this
    /// one was finished, to wrap it.
    Open {
        kind: Kind,
        parent: u32,
    },
    Close,
    Token,
    /// an `Open` whose node has been started already, as some node's parent
    Skip,
}

/// A node that has been started.
pub(crate) struct Open(usize);

/// A node that has been finished.
#[derive(Clone, Copy)]
pub(crate) struct Closed(usize);

pub(crate) struct State {
    pos: usize,
    events: usize,
    diags: usize,
    last_error: usize,
    trouble: usize,
}

pub(crate) struct P<'a> {
    pub(crate) text: &'a str,
    pub(crate) toks: &'a [Tok],
    pub(crate) pos: usize,
    events: Vec<Event>,
    pub(crate) diags: Vec<Diagnostic>,
    /// the token at which an error was last reported; a second error at one
    /// token says nothing new
    last_error: usize,
    /// whether a `{` after a path opens a block and not a struct literal:
    /// in the head of `if`, `while`, `for`, `match` and `using`
    pub(crate) no_struct: bool,
    /// whether an `as` ends the expression and is not a cast: in the head
    /// of a `using` block, where it begins the pattern (`ops.using.as`)
    pub(crate) no_cast: bool,
    /// whether a `by` at this depth belongs to the construct around the
    /// expression being read, so nothing inside it takes that `by`: in a
    /// proof that `by` gave (`ops.by.where`)
    pub(crate) outer_by: bool,
    /// whether a type is read that ends the result of a function or of a
    /// function pointer type, so that a `needs` or `gives` after it is that
    /// one's (`syntax.type`)
    pub(crate) in_result: bool,
    pub(crate) explicit_modules: bool,
    /// `pub use` is a re-export: in a manifest crate, and in the standard
    /// crates loaded without one (RFC 0085 `mod.foundation.basics`)
    pub(crate) reexports: bool,
    pub(crate) direct_captures: bool,
    /// whether this is asm code, where a label may stand (`syntax.asm.label`)
    pub(crate) asm_code: bool,
    /// whether the path type about to be read is the trait of a bound,
    /// whose type arguments may fix its associated types (`N = U`)
    pub(crate) bound_args: bool,
    /// whether the expression about to be read is a link of the condition
    /// of an `if` or a `while`, where `let p = e` may stand
    /// (`ops.match.if-let`)
    pub(crate) link: bool,
    /// whether the expression read last is a `let` link, or links joined
    /// by `&&` one of which is
    pub(crate) had_let: bool,
    /// how many times something has been found wrong, reported or not
    pub(crate) trouble: usize,
    /// where the literals start that the lexer found unclosed: what follows
    /// one on its line was meant to be inside it
    pub(crate) unclosed: Vec<u32>,
    /// Tables for reading `f<T>(x)` against `a < b`, by token, made at the
    /// first `<` that needs them: most files need none.
    pub(crate) generic: Option<GenericTables>,
}

/// What the scan for type arguments in expressions has learned.
pub(crate) struct GenericTables {
    /// for each opening bracket, the index of the token that closes it, so
    /// that a scan can step over a group at once (`NO_PAIR` if unclosed)
    pub(crate) pairs: Vec<u32>,
    /// for each `<` scanned: `SCAN_UNKNOWN`, `SCAN_NONE` if type arguments
    /// opened there cannot close, or the index of the `>` that would close
    /// them plus `SCAN_AT`
    pub(crate) scan: Vec<u32>,
    /// for each `<`, whether a try of type arguments failed there: bit 0
    /// when only `(` may follow them, bit 1 when `::` may too
    pub(crate) failed: Vec<u8>,
}

pub(crate) const SCAN_UNKNOWN: u32 = 0;
pub(crate) const SCAN_NONE: u32 = 1;
pub(crate) const SCAN_AT: u32 = 2;

impl GenericTables {
    pub(crate) fn new(toks: &[Tok]) -> GenericTables {
        GenericTables {
            pairs: bracket_pairs(toks),
            scan: vec![SCAN_UNKNOWN; toks.len()],
            failed: vec![0; toks.len()],
        }
    }
}

pub(crate) const NO_PAIR: u32 = u32::MAX;

/// For each opening bracket, the closing bracket that pairs with it.
fn bracket_pairs(toks: &[Tok]) -> Vec<u32> {
    let mut pairs = vec![NO_PAIR; toks.len()];
    let mut open: Vec<usize> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        match t.kind {
            Kind::LParen | Kind::LBracket | Kind::LBrace => open.push(i),
            Kind::RParen | Kind::RBracket | Kind::RBrace => {
                let opener = match t.kind {
                    Kind::RParen => Kind::LParen,
                    Kind::RBracket => Kind::LBracket,
                    _ => Kind::LBrace,
                };
                // a closer pairs with the nearest open bracket of its kind;
                // the brackets left open inside it stay unpaired
                if let Some(at) = open.iter().rposition(|&o| toks[o].kind == opener) {
                    pairs[open[at]] = i as u32;
                    open.truncate(at);
                }
            }
            _ => {}
        }
    }
    pairs
}

impl<'a> P<'a> {
    pub(crate) fn new(text: &'a str, toks: &'a [Tok], diags: Vec<Diagnostic>) -> P<'a> {
        let unclosed = diags
            .iter()
            .filter(|d| d.code == codes::UNCLOSED_LITERAL)
            .map(|d| d.primary.span.start)
            .collect();
        P {
            unclosed,
            generic: None,
            text,
            toks,
            pos: 0,
            events: Vec::with_capacity(toks.len() * 3),
            diags,
            last_error: usize::MAX,
            no_struct: false,
            in_result: false,
            no_cast: false,
            outer_by: false,
            explicit_modules: false,
            reexports: false,
            direct_captures: false,
            asm_code: false,
            bound_args: false,
            link: false,
            had_let: false,
            trouble: 0,
        }
    }

    /// Inside brackets of their own, a `{` after a path is a struct literal,
    /// `as` is a cast, `by` is a proof slot and a contract after a function
    /// pointer type is its own again. What was in force before, for
    /// `leave_brackets`.
    pub(crate) fn enter_brackets(&mut self) -> (bool, bool, bool, bool) {
        let before = (self.no_struct, self.no_cast, self.outer_by, self.in_result);
        self.no_struct = false;
        self.no_cast = false;
        self.outer_by = false;
        self.in_result = false;
        before
    }

    pub(crate) fn leave_brackets(&mut self, before: (bool, bool, bool, bool)) {
        (self.no_struct, self.no_cast, self.outer_by, self.in_result) = before;
    }

    /// The type that a function's or a function pointer type's result is.
    pub(crate) fn result_ty(&mut self) {
        let before = std::mem::replace(&mut self.in_result, true);
        self.ty();
        self.in_result = before;
    }

    /// Reads with `by` belonging to the construct around what `read` reads
    /// (`outer_by`).
    pub(crate) fn with_outer_by<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let before = std::mem::replace(&mut self.outer_by, true);
        let out = read(self);
        self.outer_by = before;
        out
    }

    // Reading.

    pub(crate) fn tok(&self, ahead: usize) -> Tok {
        self.toks[(self.pos + ahead).min(self.toks.len() - 1)]
    }

    pub(crate) fn nth(&self, ahead: usize) -> Kind {
        self.tok(ahead).kind
    }

    pub(crate) fn at(&self, kind: Kind) -> bool {
        self.nth(0) == kind
    }

    pub(crate) fn at_any(&self, kinds: &[Kind]) -> bool {
        kinds.contains(&self.nth(0))
    }

    pub(crate) fn text_of(&self, ahead: usize) -> &'a str {
        let t = self.tok(ahead);
        &self.text[t.start as usize..t.end as usize]
    }

    /// Whether the token `ahead` is this word. For the words that are names
    /// everywhere but in one position: `needs`, `by`, `take`.
    pub(crate) fn at_word(&self, ahead: usize, word: &str) -> bool {
        self.nth(ahead) == Kind::Ident && self.text_of(ahead) == word
    }

    /// Whether the token `ahead` touches the one after it.
    pub(crate) fn joint(&self, ahead: usize) -> bool {
        self.tok(ahead).end == self.tok(ahead + 1).start && self.nth(ahead + 1) != Kind::Eof
    }

    /// The last token taken.
    pub(crate) fn tok_before(&self) -> Tok {
        self.toks[self.pos.saturating_sub(1)]
    }

    /// The end of the last token taken: where something missing belongs.
    pub(crate) fn prev_end(&self) -> u32 {
        match self.pos {
            0 => 0,
            p => self.toks[p - 1].end,
        }
    }

    // Building.

    pub(crate) fn open(&mut self) -> Open {
        self.events.push(Event::Open {
            kind: Kind::Error,
            parent: 0,
        });
        Open(self.events.len() - 1)
    }

    pub(crate) fn close(&mut self, m: Open, kind: Kind) -> Closed {
        if let Event::Open { kind: k, .. } = &mut self.events[m.0] {
            *k = kind;
        }
        self.events.push(Event::Close);
        Closed(m.0)
    }

    /// Forget a node that was started and has nothing in it.
    pub(crate) fn abandon(&mut self, m: Open) {
        debug_assert_eq!(m.0, self.events.len() - 1);
        self.events.pop();
    }

    /// Start a node that will contain a node already finished.
    pub(crate) fn open_before(&mut self, c: Closed) -> Open {
        let m = self.open();
        if let Event::Open { parent, .. } = &mut self.events[c.0] {
            *parent = (m.0 - c.0) as u32;
        }
        m
    }

    /// Take the current token into the tree. Inlined into every rule that
    /// reads a token, so the two rare kinds are handled out of line.
    #[inline]
    pub(crate) fn bump(&mut self) {
        if matches!(self.nth(0), Kind::Eof | Kind::Label) {
            return self.bump_rare();
        }
        self.events.push(Event::Token);
        self.pos += 1;
    }

    /// The end of the file stays where it is. A label is taken, after a
    /// report unless something was missing before it and that was said.
    #[cold]
    fn bump_rare(&mut self) {
        match self.nth(0) {
            Kind::Eof => return,
            Kind::Label if !self.asm_code || self.last_error != self.pos => self.stray_label(),
            _ => {}
        }
        self.events.push(Event::Token);
        self.pos += 1;
    }

    /// Take a label that stands where one may.
    pub(crate) fn label(&mut self) {
        let name = self.text_of(0).trim_start_matches('\'');
        if name == "_" || Kind::keyword(name).is_some() {
            let message = format!("a label cannot be named `{name}`");
            self.report_label(codes::EXPECTED, message, "not the name of a label");
        }
        self.events.push(Event::Token);
        self.pos += 1;
    }

    /// A label where none may stand. Outside asm code it is most likely a
    /// lifetime as Rust writes one, and one report says that for the file.
    fn stray_label(&mut self) {
        if self.asm_code {
            self.report_label(
                codes::EXPECTED,
                format!("the label `{}` cannot stand here", self.text_of(0)),
                "a label stands before a statement, as in `'next:`, or alone as an argument of a jump",
            );
            return;
        }
        if self.diags.iter().any(|d| d.code == codes::QUOTED_LIFETIME) {
            return;
        }
        let name = self.text_of(0).trim_start_matches('\'');
        let d = Diagnostic::new(
            codes::QUOTED_LIFETIME,
            format!("`'{name}` is not how a lifetime is written"),
            self.tok(0).span(),
            "a quote starts a character, as in `'x'`",
        )
        .note("a lifetime is a logical parameter like any other, with the type `Lifetime`")
        .help(format!(
            "declare it among the generic parameters as `{name}: Lifetime` and use it as `{name}`, as in `Ref<{name}, T>`"
        ));
        self.trouble += 1;
        self.diags.push(d);
    }

    fn report_label(&mut self, code: proverb_diag::Code, message: String, label: &str) {
        self.trouble += 1;
        let span = self.tok(0).span();
        self.diags.push(Diagnostic::new(code, message, span, label));
    }

    pub(crate) fn bump_n(&mut self, n: usize) {
        for _ in 0..n {
            self.bump();
        }
    }

    pub(crate) fn eat(&mut self, kind: Kind) -> bool {
        let found = self.at(kind);
        if found {
            self.bump();
        }
        found
    }

    // Trying something that may not be there.

    pub(crate) fn save(&self) -> State {
        State {
            pos: self.pos,
            events: self.events.len(),
            diags: self.diags.len(),
            last_error: self.last_error,
            trouble: self.trouble,
        }
    }

    pub(crate) fn restore(&mut self, s: State) {
        self.pos = s.pos;
        self.events.truncate(s.events);
        self.diags.truncate(s.diags);
        self.last_error = s.last_error;
        self.trouble = s.trouble;
    }

    pub(crate) fn errors_since(&self, s: &State) -> bool {
        self.trouble > s.trouble
    }

    // Reporting.

    /// How the current token is named in a message.
    pub(crate) fn found(&self) -> String {
        match self.nth(0) {
            Kind::Eof => "the end of the file".to_string(),
            Kind::Unknown => "text that is not Proverb".to_string(),
            Kind::Label => format!("the label `{}`", self.text_of(0)),
            Kind::Str | Kind::Char => format!("the literal `{}`", self.text_of(0)),
            _ => format!("`{}`", self.text_of(0)),
        }
    }

    /// Report, unless an error was already reported at this token: by the
    /// parser, or by the lexer if the token is text it could not read.
    pub(crate) fn report(&mut self, d: impl FnOnce(&Self) -> Diagnostic) {
        self.trouble += 1;
        let before = self.tok_before();
        let after_unclosed = self
            .unclosed
            .iter()
            .any(|s| (before.start..before.end).contains(s));
        // outside asm code no label may stand, which is said as it is taken
        let reported = self.at(Kind::Unknown) || self.at(Kind::Label) && !self.asm_code;
        if self.last_error != self.pos && !reported && !after_unclosed {
            let d = d(self);
            self.diags.push(d);
        }
        self.last_error = self.pos;
    }

    /// [`Self::report`] about the token at `at`, which has been passed: an
    /// error reported since, further on, does not hide this one.
    pub(crate) fn report_at(&mut self, at: usize, d: impl FnOnce(&Self) -> Diagnostic) {
        let here = std::mem::replace(&mut self.pos, at);
        self.report(d);
        self.pos = here;
        self.last_error = here;
    }

    /// Pass over tokens, silently, until `stop` holds outside any bracket
    /// opened on the way, or a bracket closes that was not. For what is
    /// left of a part of the program in which an error has been reported:
    /// whatever else is wrong there would be reported because of the first.
    pub(crate) fn skip_until(&mut self, stop: impl Fn(&Self) -> bool) {
        let mut depth = 0usize;
        let m = self.open();
        let start = self.pos;
        loop {
            match self.nth(0) {
                Kind::Eof => break,
                _ if depth == 0 && stop(self) => break,
                Kind::LBrace | Kind::LParen | Kind::LBracket => depth += 1,
                Kind::RBrace | Kind::RParen | Kind::RBracket if depth == 0 => break,
                Kind::RBrace | Kind::RParen | Kind::RBracket => depth -= 1,
                _ => {}
            }
            self.bump();
        }
        if self.pos == start {
            self.abandon(m);
        } else {
            self.close(m, Kind::Error);
            self.last_error = self.pos;
        }
    }

    /// Something is missing where the current token is. `what` names it:
    /// "a type", "the name of the function".
    pub(crate) fn expected(&mut self, what: &str) {
        self.report(|p| {
            let reserved = matches!(
                p.nth(0),
                Kind::Export | Kind::Import | Kind::OldInterface | Kind::OldRewrite
            );
            let msg = if reserved {
                format!("{} is a reserved word; expected {what}", p.found())
            } else if p.nth(0).is_keyword() && p.nth(1) == Kind::Colon {
                // `match: T`, where a name is meant
                let found = p.found();
                format!("expected {what}, found {found}: {found} is a keyword and cannot be a name")
            } else {
                format!("expected {what}, found {}", p.found())
            };
            Diagnostic::new(
                codes::EXPECTED,
                msg,
                p.tok(0).span(),
                format!("expected {what}"),
            )
        });
    }

    /// Take a token of this kind, or report that `what` is missing.
    pub(crate) fn expect(&mut self, kind: Kind, what: &str) -> bool {
        if self.eat(kind) {
            return true;
        }
        self.expected(what);
        false
    }

    /// Take a punctuation mark that ends or separates something, or report
    /// it missing just after the last token, where it belongs, with the fix.
    pub(crate) fn expect_after(&mut self, kind: Kind, what: &str) -> bool {
        if self.eat(kind) {
            return true;
        }
        self.report(|p| {
            let mark = kind.describe();
            let here = Span::at(p.prev_end());
            Diagnostic::new(
                codes::EXPECTED,
                format!("expected {mark} {what}, found {}", p.found()),
                here,
                format!("{mark} belongs here"),
            )
            .fix(format!("add {mark}"), here, mark.trim_matches('`'))
        });
        false
    }

    /// Put the current token in an `Error` node. The caller has reported it.
    pub(crate) fn skip(&mut self) {
        let m = self.open();
        self.bump();
        self.close(m, Kind::Error);
    }

    /// An opening bracket was never closed. `open` is its token; parsing
    /// gave up at the current token.
    pub(crate) fn unclosed(&mut self, open: Tok, what: &str) {
        self.report(|p| {
            let closer = match open.kind {
                Kind::LParen => "`)`",
                Kind::LBracket => "`]`",
                Kind::LBrace => "`}`",
                Kind::Lt => "`>`",
                _ => "`|`",
            };
            let opener = &p.text[open.start as usize..open.end as usize];
            let why = match p.nth(0) {
                Kind::Eof => "the file ends here".to_string(),
                _ => format!("{} cannot be inside {what}", p.found()),
            };
            let d = Diagnostic::new(
                codes::UNCLOSED_BRACKET,
                format!("this `{opener}` is never closed"),
                open.span(),
                format!("{what} opened here"),
            )
            .also(
                p.tok(0).span(),
                format!("{why}, so a {closer} is missing before it"),
            );
            match p.misindented_brace(open) {
                Some(inner) => d.also(
                    inner.span(),
                    "this `{` is closed by a `}` indented differently; the missing `}` may be its own",
                ),
                None => d,
            }
        });
    }

    /// How far the line a token is on is indented, and whether the token is
    /// the first thing on its line.
    fn indent_of(&self, t: Tok) -> (usize, bool) {
        let before = &self.text[..t.start as usize];
        let line = before.rfind('\n').map_or(0, |i| i + 1);
        let lead =
            self.text[line..].len() - self.text[line..].trim_start_matches([' ', '\t']).len();
        (lead, line + lead == t.start as usize)
    }

    /// When a `{` is left open at the end, the brace that lost its `}` is
    /// usually a later one, which then took the `}` meant for an outer
    /// brace. Such a pair shows: its `}` starts a line indented differently
    /// from the line its `{` is on. The first such `{` after `open`, if any.
    fn misindented_brace(&self, open: Tok) -> Option<Tok> {
        if open.kind != Kind::LBrace {
            return None;
        }
        let first = self.toks.iter().position(|t| t.start == open.start)? + 1;
        let mut stack: Vec<Tok> = Vec::new();
        let mut found: Option<Tok> = None;
        for t in &self.toks[first..self.pos.max(first)] {
            match t.kind {
                Kind::LBrace => stack.push(*t),
                Kind::RBrace => {
                    let opener = stack.pop()?;
                    let (close_indent, starts_line) = self.indent_of(*t);
                    if starts_line && close_indent != self.indent_of(opener).0 {
                        // of nested pairs the outermost is where the shift began
                        found = Some(match found {
                            Some(f) if f.start < opener.start => f,
                            _ => opener,
                        });
                    }
                }
                _ => {}
            }
        }
        found
    }

    /// Turn what was recorded into a tree.
    pub(crate) fn finish(mut self) -> (Tree, Vec<Diagnostic>) {
        let mut elems: Vec<Elem> = Vec::with_capacity(self.events.len());
        let mut stack = Vec::new();
        // Forward parents occur only on wrapped nodes. Reuse their scratch
        // space instead of allocating a one-element vector for every node.
        let mut parents = Vec::new();
        let mut tok = 0usize;
        // tokens are bytes apart; a node with no token is at the next one
        let start_of = |tok: usize, toks: &[Tok]| toks[tok.min(toks.len() - 1)].start;
        for i in 0..self.events.len() {
            match std::mem::replace(&mut self.events[i], Event::Skip) {
                Event::Open { kind, parent } => {
                    // this node, then the nodes that wrap it, innermost first
                    parents.clear();
                    let mut at = i;
                    let mut step = parent;
                    while step != 0 {
                        at += step as usize;
                        match std::mem::replace(&mut self.events[at], Event::Skip) {
                            Event::Open { kind, parent } => {
                                parents.push(kind);
                                step = parent;
                            }
                            _ => unreachable!("a parent is an open event"),
                        }
                    }
                    for kind in parents.iter().rev().copied().chain([kind]) {
                        stack.push((elems.len(), tok));
                        let start = start_of(tok, self.toks);
                        elems.push(Elem {
                            kind,
                            start,
                            end: start,
                            next: 0,
                        });
                    }
                }
                Event::Close => {
                    let (node, first) = stack.pop().expect("a close has an open");
                    let end = elems.len();
                    // The last consumed token ends this node, even if it
                    // has empty children located at the following token.
                    if tok > first {
                        elems[node].end = self.toks[tok - 1].end;
                    } else if end > node + 1 {
                        elems[node].end = elems[end - 1].end.max(elems[node].start);
                    }
                    elems[node].next = end as u32;
                }
                Event::Token => {
                    let t = self.toks[tok];
                    tok += 1;
                    elems.push(Elem {
                        kind: t.kind,
                        start: t.start,
                        end: t.end,
                        next: elems.len() as u32 + 1,
                    });
                }
                Event::Skip => {}
            }
        }
        debug_assert!(stack.is_empty());
        (Tree::new(elems), self.diags)
    }
}
