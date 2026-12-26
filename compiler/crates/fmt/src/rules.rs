use super::{
    FormatError,
    document::{Document, Gap, Gap::*},
};
use proverb_syntax::{
    Kind::{self, *},
    Node, Parsed, Span,
};

pub fn format<'a>(source: &'a str, parsed: &'a Parsed) -> Result<String, FormatError> {
    let mut f = Formatter {
        doc: Document::default(),
        source,
        comments: &parsed.comments,
        pos: 0,
        suppressed: false,
        // A relative error mark refers to a physical line. Keep every line
        // boundary in these files, including empty lines between marks.
        fixed: parsed.comments.iter().any(|s| {
            source[s.start as usize..s.end as usize]
                .strip_prefix("//~")
                .is_some_and(|s| s.starts_with('^') || s.trim_start().starts_with("error"))
        }),
    };
    if source.starts_with('\u{feff}') {
        f.doc.text("\u{feff}");
        f.pos = 3;
    }
    f.node(parsed.tree.root(), 0, 0)?;
    f.gap(source.len(), Tight, 0, 0, true);
    Ok(f.doc.render(100))
}

struct Formatter<'a> {
    doc: Document<'a>,
    source: &'a str,
    comments: &'a [Span],
    pos: usize,
    fixed: bool,
    suppressed: bool,
}

impl<'a> Formatter<'a> {
    // Consume the trivia between siblings once. End-of-line comments stay
    // beside the preceding token, even when the surrounding group breaks.
    fn gap(&mut self, end: usize, mut gap: Gap, depth: usize, comment_depth: usize, eof: bool) {
        while let Some((&s, rest)) = self.comments.split_first() {
            if s.start as usize >= end {
                break;
            }
            self.comments = rest;
            if (s.start as usize) < self.pos {
                continue;
            }
            let start = s.start as usize;
            let whitespace = &self.source[self.pos..start];
            let sep = if !whitespace.contains('\n') {
                Space
            } else if gap == Blank || whitespace.matches('\n').count() > 1 {
                Blank
            } else {
                Line
            };
            self.separator(whitespace, sep, comment_depth);
            let comment = &self.source[start..s.end as usize];
            self.doc.text(comment);
            match comment.trim_end() {
                "// fmt: off" => self.suppressed = true,
                "// fmt: on" => self.suppressed = false,
                _ => {}
            }
            self.pos = s.end as usize;
            gap = Line;
        }
        if eof && self.suppressed {
            self.doc.text(&self.source[self.pos..end]);
        } else if !eof {
            let ws = &self.source[self.pos..end];
            if gap == Line && ws.matches('\n').count() > 1 {
                gap = Blank;
            }
            self.separator(ws, gap, depth);
        }
        self.pos = end;
    }

    fn separator(&mut self, ws: &'a str, gap: Gap, depth: usize) {
        if self.pos == 0 || (self.pos == 3 && self.source.starts_with('\u{feff}')) {
            if self.fixed {
                for _ in ws.matches('\n') {
                    self.doc.text("\n");
                }
            }
            return;
        }
        if self.suppressed {
            self.doc.text(ws);
        } else if self.fixed {
            let lines = ws.matches('\n').count();
            if lines > 0 {
                for _ in 1..lines {
                    self.doc.text("\n");
                }
                self.doc.gap(Line, depth);
            } else if !matches!(gap, Tight | Soft) {
                self.doc.gap(Space, depth);
            }
        } else {
            self.doc.gap(gap, depth);
        }
    }

    fn node(&mut self, n: Node<'a>, depth: usize, level: usize) -> Result<(), FormatError> {
        let k = n.kind();
        if n.is_token() || matches!(k, FormatLit | AssertExpr | AssertEqExpr | Attr | CfgExpr) {
            self.doc.text(n.text(self.source));
            self.pos = n.span().end as usize;
            return Ok(());
        }
        if level > 256 {
            return Err(FormatError::Depth);
        }
        let tail = super::commas::list_tail(n);
        // A match supplies its own indentation. Keep the parentheses of
        // @(match ...) and @(r === match ...) attached to the expression.
        let wraps_match = k == ParenExpr
            && n.children()
                .any(|c| c.kind() == MatchExpr || compares_to_match(c));
        let comparison = compares_to_match(n);
        let mut clause = false;
        let mut after_attribute = false;
        let mut continuation = false;
        let mut inside = false;
        let mut prev = None;
        self.doc.start();
        for c in n.children() {
            let cur = c.kind();
            if !self.fixed
                && !self.suppressed
                && let Some((close, comma)) = tail
            {
                if comma == Some(c.index()) {
                    // Do not move a comma across a comment.
                    if self.source[self.pos..c.span().start as usize]
                        .trim()
                        .is_empty()
                    {
                        self.pos = c.span().end as usize;
                        continue;
                    }
                } else if close == c.index() && prev != Some(Comma) {
                    self.doc.trailing_comma();
                }
            }
            let closing = inside && closes(k, cur);
            let opening = !inside && opens(k, cur);
            let mut d = depth + usize::from(inside && !closing);
            let mut sep = match prev {
                None => Tight,
                Some(p) => spacing(k, p, cur, inside),
            };
            if wraps_match && inside {
                sep = Tight;
                d = depth;
            }
            if after_attribute {
                sep = Line;
            }
            let body = clause && matches!(cur, Block | ItemList | FieldList | VariantList | Semi);
            if matches!(cur, Needs | Gives | WhereClause) {
                clause = true;
                sep = Wrap;
                d += usize::from(cur != WhereClause);
            } else if body {
                // Reserve the brace (or semicolon) but exclude the body from
                // the fit test, even when the body contains hard line breaks.
                if cur != Semi {
                    sep = Wrap;
                }
                clause = false;
            } else if k == WhereClause && cur == WherePred {
                sep = Wrap;
                d += 1;
            } else if matches!(
                k,
                BinExpr
                    | ChainExpr
                    | ByExpr
                    | QuantExpr
                    | RewriteStmt
                    | ProveExpr
                    | WithPerms
                    | MethodCall
                    | FieldExpr
                    | LetStmt
            ) {
                if !inside && !comparison && matches!(sep, Wrap | Soft) {
                    continuation = true;
                }
                d += usize::from(continuation);
            }
            if prev.is_some() || k == File {
                self.gap(
                    c.span().start as usize,
                    sep,
                    d,
                    d + usize::from(closing),
                    false,
                );
            }
            // Fit the operator with the match header, independently of the
            // arms. The suffix pass counts through the opening brace.
            if after_attribute || body || (comparison && cur == MatchExpr && prev.is_some()) {
                self.doc.end(usize::from(body));
                self.doc.start();
            }
            after_attribute =
                matches!(cur, Attr | TrustedNote) || (cur == Bounds && c.child(Hash).is_some());
            self.node(c, d, level + 1)?;
            if opening {
                inside = true;
            }
            if closing {
                inside = false;
            }
            prev = Some(cur);
        }
        self.doc.end(0);
        Ok(())
    }
}

fn compares_to_match(expr: Node<'_>) -> bool {
    if expr.kind() != BinExpr {
        return false;
    }
    let mut children = expr.children().skip(1);
    // The first token of <==> is Lt. Logical connectives such as &&
    // and ==> retain their usual continuation indentation.
    matches!(
        children.next().map(|c| c.kind()),
        Some(EqEqEq | EqEq | NeEq | Ne | Lt | Gt)
    ) && children.last().is_some_and(|c| c.kind() == MatchExpr)
}

fn opens(k: Kind, t: Kind) -> bool {
    match t {
        LBracket if k == Bounds => false,
        LParen | LBracket | LBrace => true,
        Lt => matches!(
            k,
            GenericArgs | Generics | AnyNames | UsingKey | QualifiedType | QualifiedExpr
        ),
        Pipe => matches!(k, Params | ClosureType),
        _ => false,
    }
}

fn closes(k: Kind, t: Kind) -> bool {
    matches!(t, RParen | RBracket | RBrace)
        || (t == Gt && opens(k, Lt))
        || (t == Pipe && opens(k, Pipe))
}

fn spacing(k: Kind, p: Kind, c: Kind, inside: bool) -> Gap {
    if k == File {
        return if p == Shebang || (p == UseItem && c == UseItem) {
            Line
        } else {
            Blank
        };
    }
    let block = matches!(
        k,
        Block
            | ItemList
            | VariantList
            | FieldList
            | PropItem
            | ForeignBlock
            | ModItem
            | SpecModItem
            | ImplModItem
    );
    if inside && (opens(k, p) || closes(k, c)) {
        if opens(k, p) && closes(k, c) {
            return Tight;
        }
        if block {
            return Line;
        }
        if matches!(k, StructExpr | StructPat | NamedPerms | MatchExpr) {
            return Wrap;
        }
        return Soft;
    }
    if matches!(c, Comma | Semi | Colon | ColonColon | Question) || p == ColonColon {
        return Tight;
    }
    if p == Attr || p == TrustedNote {
        return Line;
    }

    // A block arm may omit its comma. Never join two such arms with a space.
    if k == MatchExpr && p == MatchArm && c == MatchArm {
        return Line;
    }
    if inside && block {
        return if matches!(k, ItemList | ModItem | SpecModItem | ImplModItem)
            && !(p == UseItem && c == UseItem)
        {
            Blank
        } else {
            Line
        };
    }
    if p == Comma {
        return Wrap;
    }
    if matches!(k, RangeExpr | RangePat) {
        return Tight;
    }
    if matches!(k, BinExpr | ChainExpr | AssignExpr) {
        if p.is_token() && c.is_token() {
            return Tight;
        }
        if c.is_token() && k != AssignExpr {
            return Wrap;
        }
        return Space;
    }
    if c == Dot {
        return Soft;
    }
    if k == Variant && c == TupleType {
        return Tight;
    }
    if k == LetStmt
        && p == Eq
        && matches!(
            c,
            ClosureExpr | QuantExpr | BinExpr | ChainExpr | CallExpr | MethodCall
        )
    {
        return Wrap;
    }
    if (k == Bounds && p == LBracket)
        || (k == ProveExpr && p == Prove)
        || p == Hash && c == LBracket
        || c == RBracket
        || c == DeriveArgs
    {
        return Tight;
    }
    if p == Dot
        || matches!(
            c,
            GenericArgs | Generics | ValueArgs | TupleFieldList | AnyNames
        )
        || (c == Params && !matches!(k, ClosureExpr | QuantExpr))
        || (c == Args && !matches!(p, Hash | At))
        || (c == LBracket && k == IndexExpr)
        || (c == LParen && !matches!(p, At | Return | Kind::Break | Eq | Arrow | FatArrow))
        || (c == Bang && !matches!(p, Colon | Eq | Arrow))
        || (p == Bang && !matches!(k, NeverType))
        || (p == Amp && matches!(k, RefType | RefPat | SelfParam | RefExpr))
        || (p == At && k == ProofType)
        || (p == Minus && matches!(k, Lit | LitPat | GenericArgs | GenericParam))
        || k == PrefixExpr
        || (k == Bound && p == Question)
    {
        return Tight;
    }
    if (k == QuantExpr && p == Params)
        || (k == WithPerms && c == Hash && p != Kind::Break)
        || (k == ByExpr && c == Ident)
        || (k == ProveExpr && c == Ident)
        || (k == RewriteStmt && matches!(c, FatArrow | Ident))
    {
        return Wrap;
    }
    Space
}
