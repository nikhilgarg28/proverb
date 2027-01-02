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
        // A macro can read the exact source between the first and last tokens
        // of each argument. Even changing spaces in an inner expression is observable.
        if n.is_token()
            || matches!(
                k,
                FormatLit | AssertExpr | AssertEqExpr | BangExpr | Attr | CfgExpr
            )
        {
            self.doc.text(n.text(self.source));
            self.pos = n.span().end as usize;
            return Ok(());
        }
        if level > 256 {
            return Err(FormatError::Depth);
        }
        let tail = super::commas::list_tail(n);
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
                // A whole signature splice follows the generated name.
                Some(_) if cur == Params && c.child(Splice).is_some() => Space,
                Some(p) => spacing(k, p, cur, inside),
            };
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
                    | ProveExpr
                    | WithPerms
                    | MethodCall
                    | FieldExpr
                    | DerefExpr
                    | LetStmt
            ) {
                if !inside && matches!(sep, Wrap | Soft) {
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
            if after_attribute || body {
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
    if (matches!(k, TemplateExpr | IfExpr | MatchExpr) && (p == TemplateOpen || c == TemplateClose))
        || (matches!(k, Splice | IfExpr | MatchExpr | ForExpr) && p == Dollar)
    {
        return Tight;
    }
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
            | MatchExpr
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
        if matches!(k, StructExpr | StructPat | NamedPerms) {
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
        || c == DotStar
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
        || (p == Amp && matches!(k, RefType | RefPat | SelfParam | RefExpr | Capture))
        || (p == DotDot && k == Param)
        || (p == At && k == ProofType)
        || (p == Minus && matches!(k, Lit | LitPat | GenericArgs | GenericParam | Variant))
        || k == PrefixExpr
        || (p == Star && matches!(k, DerefExpr | Capture))
        || (k == Bound && p == Question)
    {
        return Tight;
    }
    if (k == QuantExpr && p == Params)
        || (k == WithPerms && c == Hash && p != Kind::Break)
        || (k == ByExpr && c == Ident)
        || (k == ProveExpr && c == Ident)
    {
        return Wrap;
    }
    Space
}
