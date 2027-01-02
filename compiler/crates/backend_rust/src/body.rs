//! Only the resolved operation decides what Rust to write. In particular a
//! call to a user function called truncate is an ordinary call.
use crate::{Item, Result, integer, name};
use proverb_syntax::Kind;
use proverb_typed::{
    BindMode, Block, Entry, Expr, ExprKind as E, FnDecl, Lit, LocalId, Mode, PatKind, PrimOp, Stmt,
    Ty,
};

pub(super) struct Body<'a, 's, 't> {
    pub item: &'a mut Item<'s, 't>,
    pub fun: &'s FnDecl,
    pub loans: Vec<Mode>,
    pub test: bool,
}

const ASSIGN: u8 = 1;
const COMPARE: u8 = 2;
const CAST: u8 = 10;
const PREFIX: u8 = 11;
const POSTFIX: u8 = 12;

fn operator(op: PrimOp) -> (&'static str, u8) {
    use PrimOp::*;
    match op {
        Add => ("+", 8),
        Sub => ("-", 8),
        Mul => ("*", 9),
        Div => ("/", 9),
        Rem => ("%", 9),
        Shl => ("<<", 7),
        Shr => (">>", 7),
        BitAnd => ("&", 6),
        BitXor => ("^", 5),
        BitOr => ("|", 4),
        Eq => ("==", COMPARE),
        Ne => ("!=", COMPARE),
        Lt => ("<", COMPARE),
        Le => ("<=", COMPARE),
        Gt => (">", COMPARE),
        Ge => (">=", COMPARE),
        Neg => ("-", PREFIX),
        Not => ("!", PREFIX),
    }
}

impl Body<'_, '_, '_> {
    fn local(&self, id: LocalId) -> Result<&str> {
        name(&self.fun.locals[id.0 as usize].name)
    }

    pub fn block(&mut self, block: &Block) -> Result<String> {
        let mut out = String::from("{\n");
        if self.test && self.fun.body.as_ref().is_some_and(|b| b.node == block.node) {
            out += &format!("crate::{}::strict();\n", self.item.names.testing);
        }
        for stmt in &block.stmts {
            let node = match stmt {
                Stmt::Expr(e) => e.node,
                Stmt::Let { pat, .. } => pat.node,
            };
            let syntax = self.item.file.parsed.tree.node(node.0);
            let let_stmt = syntax.parent().filter(|n| n.kind() == Kind::LetStmt);
            let span = crate::written(self.item.file, let_stmt.unwrap_or(syntax).span());
            self.item.comments.before(span.start, &mut out);
            let start = out.len();
            match stmt {
                Stmt::Let {
                    pat,
                    init: Some(e),
                    els: None,
                    ..
                } => {
                    if matches!(self.item.decl.ty(pat.ty), Ty::Proof(_)) {
                        self.erase_proof(e)?;
                        self.item.comments.erased(span.end, &mut out);
                        continue;
                    }
                    let PatKind::Bind {
                        local,
                        mode,
                        sub: None,
                    } = pat.kind
                    else {
                        return Err("only simple let bindings are supported".into());
                    };
                    let binding = &self.fun.locals[local.0 as usize];
                    let mutable = if binding.mutable { "mut " } else { "" };
                    let loan = match mode {
                        BindMode::ByRef => Mode::Shr,
                        BindMode::ByRefMut => Mode::Mut,
                        BindMode::ByValue => Mode::Val,
                    };
                    // A let borrow is recorded on the pattern. Its
                    // initializer is the bare place, unlike a call argument.
                    let value = match loan {
                        Mode::Val => self.expr(e, 0)?,
                        _ if matches!(e.kind, E::IndexRange { .. }) => {
                            format!("{}{}", crate::sigil(loan), self.expr(e, PREFIX)?)
                        }
                        _ => return Err("a local borrow other than a slice range".into()),
                    };
                    self.loans[local.0 as usize] = loan;
                    // A comment can separate the pattern from its annotation.
                    // Losing the type can make Rust default the initializer to i32.
                    let ty = if let_stmt.is_some_and(|n| n.child(Kind::Colon).is_some()) {
                        format!(": {}{}", crate::sigil(loan), self.item.ty(pat.ty)?)
                    } else {
                        String::new()
                    };
                    out.push_str(&format!(
                        "let {mutable}{}{ty} = {value};",
                        self.local(local)?
                    ));
                }
                Stmt::Let { .. } => return Err("uninitialized let or let-else".into()),
                Stmt::Expr(e) => {
                    match &e.kind {
                        E::Assign { place, value }
                            if matches!(self.item.decl.ty(place.ty), Ty::Proof(_))
                                && matches!(place.kind, E::Local(_)) =>
                        {
                            self.erase_proof(value)?;
                            self.item.comments.erased(span.end, &mut out);
                            continue;
                        }
                        E::Prove(_) | E::Hole => {
                            self.erase_proof(e)?;
                            self.item.comments.erased(span.end, &mut out);
                            continue;
                        }
                        E::Lit(Lit::Unit) => continue,
                        _ => {}
                    }
                    out.push_str(&self.expr(e, 0)?);
                    if !matches!(e.kind, E::If { .. } | E::While { .. } | E::Block(_)) {
                        out.push(';');
                    }
                }
            }
            self.item.comments.finish(span.end, &mut out, start);
        }
        if let Some(e) = &block.tail
            && !matches!(e.kind, E::Lit(Lit::Unit))
        {
            self.item
                .comments
                .before(self.item.span(e.node).start, &mut out);
            let start = out.len();
            out.push_str(&self.expr(e, 0)?);
            self.item
                .comments
                .finish(self.item.span(e.node).end, &mut out, start);
        }
        self.item
            .comments
            .before(self.item.span(block.node).end, &mut out);
        out.push('}');
        Ok(out)
    }

    fn erase_proof(&mut self, e: &Expr) -> Result<()> {
        // A runtime call returning a proof can have effects. Only these
        // proof forms are known to disappear without evaluating any code.
        if !matches!(e.kind, E::Hole | E::Prove(_)) {
            return Err("cannot erase this proof initializer without checking its effects".into());
        }
        self.item.note(e.node, "proof erased");
        Ok(())
    }

    // Proverb never reduces a shift count modulo the word width. Keep
    // the normal spelling for small constants. For a large count even
    // the high bits of a u64 or u128 count matter. Signed right shifts
    // replicate the sign, so W - 1 shifts are sufficient.
    fn wide_shift(&mut self, left: bool, a: &Expr, b: &Expr) -> Result<Option<String>> {
        let Ty::Int(t) = self.item.decl.ty(a.ty) else {
            return Err("shift of a non-integer".into());
        };
        let ty = integer(*t);
        let width = ty[1..].parse::<u32>().unwrap_or(16);
        if matches!(&b.kind, E::Lit(Lit::Int(v)) if v.parse::<u32>().is_ok_and(|n| n < width)) {
            return Ok(None);
        }
        let x = self.expr(a, POSTFIX)?;
        let count = self.expr(b, POSTFIX)?;
        let n = match self.item.decl.ty(b.ty) {
            Ty::Int(proverb_typed::IntTy::U32) => count,
            Ty::Int(t) if integer(*t).starts_with('u') => {
                format!("({count} as u128).min(128) as u32")
            }
            _ => return Err("shift count must be unsigned".into()),
        };
        Ok(Some(if left {
            format!("{x}.unbounded_shl({n})")
        } else if ty.starts_with('i') {
            format!("{x}.wrapping_shr(({n}).min({ty}::BITS - 1))")
        } else {
            format!("{x}.unbounded_shr({n})")
        }))
    }

    fn expr(&mut self, e: &Expr, min: u8) -> Result<String> {
        let item = self.item.decl;
        let (mut text, precedence) = match &e.kind {
            E::Local(id) => (self.local(*id)?.to_owned(), POSTFIX),
            E::Use { place, .. } => return self.expr(place, min),
            E::Borrow { mode, place } => {
                if let E::Local(id) = place.kind
                    && self.loans[id.0 as usize] != Mode::Val
                {
                    return self.expr(place, min);
                }
                (
                    format!("{}{}", crate::sigil(*mode), self.expr(place, PREFIX)?),
                    PREFIX,
                )
            }
            E::Lit(Lit::Bool(b)) => (b.to_string(), POSTFIX),
            E::Array(elements) if matches!(item.ty(e.ty), Ty::Array { elem, .. } if matches!(item.ty(*elem), Ty::Int(_))) =>
            {
                let values = elements
                    .iter()
                    .map(|v| self.expr(v, 0))
                    .collect::<Result<Vec<_>>>()?;
                (format!("[{}]", values.join(", ")), POSTFIX)
            }
            E::Lit(Lit::Unit) => ("()".into(), POSTFIX),
            E::Lit(Lit::Int(value)) => {
                let Ty::Int(int) = item.ty(e.ty) else {
                    return Err("non-machine integer".into());
                };
                let raw = self.item.written(e.node).trim();
                // The checker represents a negated literal as a single
                // integer. Keep the sign attached, even for the minimum
                // signed value whose positive magnitude would overflow.
                if raw.starts_with('-')
                    && self.item.file.parsed.tree.node(e.node.0).kind() == Kind::PrefixExpr
                {
                    let suffix = integer(*int);
                    let number = if raw.ends_with(suffix) {
                        raw.to_owned()
                    } else {
                        format!("{raw}{suffix}")
                    };
                    return Ok(if min > PREFIX {
                        format!("({number})")
                    } else {
                        number
                    });
                }
                // A folded expression or a constant use is not a literal.
                if !raw.starts_with(|c: char| c.is_ascii_digit())
                    || !raw.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    return Err(format!("cannot preserve the spelling of integer {value}"));
                }
                let suffix = integer(*int);
                // A cast or method receiver has no expected type. Neither
                // does an unannotated local initialized with a literal.
                let free = matches!(min, CAST | POSTFIX)
                    || self
                        .item
                        .file
                        .parsed
                        .tree
                        .node(e.node.0)
                        .parent()
                        .is_some_and(|n| {
                            n.kind() == Kind::LetStmt && n.child(Kind::Colon).is_none()
                        });
                let number = if free && !raw.ends_with(suffix) {
                    format!("{raw}{suffix}")
                } else {
                    raw.to_owned()
                };
                (number, POSTFIX)
            }
            E::Field { base, field } => (
                format!("{}.{}", self.expr(base, POSTFIX)?, name(field)?),
                POSTFIX,
            ),
            E::Len { base } => (format!("{}.len()", self.expr(base, POSTFIX)?), POSTFIX),
            // typed_out::projects_element and elaboration have checked
            // the selected Index/IndexMut implementation. An arbitrary
            // overloaded index is a Call and cannot take this path.
            E::Index { base, index, .. }
                if matches!(item.ty(base.ty), Ty::Slice(_))
                    && matches!(item.ty(index.ty), Ty::Int(proverb_typed::IntTy::Usize)) =>
            {
                (
                    format!("{}[{}]", self.expr(base, POSTFIX)?, self.expr(index, 0)?),
                    POSTFIX,
                )
            }
            E::IndexRange {
                base,
                start: Some(lo),
                end: Some(hi),
                ..
            } => (
                format!(
                    "{}[{}..{}]",
                    self.expr(base, POSTFIX)?,
                    self.expr(lo, 0)?,
                    self.expr(hi, 0)?
                ),
                POSTFIX,
            ),
            E::Prim { op, args, .. } => {
                if matches!(op, PrimOp::Shl | PrimOp::Shr)
                    && let [a, b] = args.as_slice()
                    && let Some(shift) = self.wide_shift(*op == PrimOp::Shl, a, b)?
                {
                    return Ok(shift);
                }
                let (symbol, prec) = operator(*op);
                let value = match args.as_slice() {
                    [a] if prec == PREFIX => format!("{symbol}{}", self.expr(a, PREFIX)?),
                    [a, b] if prec != PREFIX => {
                        let left = self.expr(a, prec + u8::from(prec == COMPARE))?;
                        let right = self.expr(b, prec + 1)?;
                        format!("{left} {symbol} {right}")
                    }
                    _ => return Err("primitive operation with unexpected operands".into()),
                };
                (value, prec)
            }
            E::Cast { value, .. }
                if matches!((item.ty(value.ty), item.ty(e.ty)), (Ty::Int(_), Ty::Int(_))) =>
            {
                (
                    format!("{} as {}", self.expr(value, CAST)?, self.item.ty(e.ty)?),
                    CAST,
                )
            }
            E::Call {
                callee,
                args,
                needs,
            } => {
                let path = item.path_of(callee.item);
                if needs.iter().any(|n| matches!(n, Entry::Passed(_))) {
                    return Err(format!("explicit permission argument on call to {path}"));
                }
                if self.item.names.items.contains(path) {
                    if needs.iter().any(|n| matches!(n, Entry::Perm { .. })) {
                        return Err(format!("permission on call to {path}"));
                    }
                    let file = self.item.file;
                    let call = file.parsed.tree.node(e.node.0);
                    let target = match self.item.imports.spelling(call, &file.text, path) {
                        Some(alias) => alias,
                        None => self.item.reference(path)?,
                    };
                    let args = args
                        .iter()
                        .map(|a| self.expr(a, 0))
                        .collect::<Result<Vec<_>>>()?;
                    (format!("{target}({})", args.join(", ")), POSTFIX)
                } else {
                    let path = path
                        .strip_prefix("foundation::")
                        .or_else(|| path.strip_prefix("std::"))
                        .unwrap_or(path);
                    let (owner, method) = path.rsplit_once("::").unwrap_or(("", path));
                    match (owner, method, args.as_slice()) {
                        ("ops::Truncate", "truncate", [a])
                            if matches!(
                                (item.ty(a.ty), item.ty(e.ty)),
                                (Ty::Int(_), Ty::Int(_))
                            ) =>
                        {
                            (
                                format!("{} as {}", self.expr(a, CAST)?, self.item.ty(e.ty)?),
                                CAST,
                            )
                        }
                        (
                            owner,
                            "wrapping_mul" | "wrapping_add" | "wrapping_sub" | "wrapping_shl"
                            | "wrapping_shr",
                            [a, b],
                        ) if owner.starts_with("prim::impl#")
                            && matches!(item.ty(e.ty), Ty::Int(_)) =>
                        {
                            if matches!(method, "wrapping_shl" | "wrapping_shr")
                                && let Some(shift) =
                                    self.wide_shift(method == "wrapping_shl", a, b)?
                            {
                                return Ok(shift);
                            }
                            (
                                format!(
                                    "{}.{method}({})",
                                    self.expr(a, POSTFIX)?,
                                    self.expr(b, 0)?
                                ),
                                POSTFIX,
                            )
                        }
                        ("ops", "assert", [condition]) if self.test => (
                            format!(
                                "crate::{}::check({})",
                                self.item.names.testing,
                                self.expr(condition, 0)?
                            ),
                            POSTFIX,
                        ),
                        _ => return Err(format!("call to {path}")),
                    }
                }
            }
            E::Struct { fields, base: None } => {
                let ty = self.item.ty(e.ty)?;
                let parts = fields
                    .iter()
                    .map(|(field, value)| {
                        let field = name(field)?;
                        let v = self.expr(value, 0)?;
                        Ok(if v == field {
                            v
                        } else {
                            format!("{field}: {v}")
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                (format!("{ty} {{ {} }}", parts.join(", ")), POSTFIX)
            }
            E::Variant { variant, fields } if self.item.option(e.ty) => {
                match (variant.as_str(), fields.as_slice()) {
                    ("None", []) => ("None".into(), POSTFIX),
                    ("Some", [v]) => (format!("Some({})", self.expr(v, 0)?), POSTFIX),
                    _ => return Err("unrecognized Option constructor".into()),
                }
            }
            E::Assign { place, value } => {
                if !matches!(place.kind, E::Local(_) | E::Index { .. })
                    || !matches!(
                        value.kind,
                        E::Local(_)
                            | E::Lit(_)
                            | E::Use { .. }
                            | E::Prim { .. }
                            | E::Call { .. }
                            | E::Cast { .. }
                            | E::Field { .. }
                    )
                {
                    return Err("assignment with an unsupported evaluation order".into());
                }
                (
                    format!("{} = {}", self.expr(place, 0)?, self.expr(value, 0)?),
                    ASSIGN,
                )
            }
            E::Block(b) => (self.block(b)?, POSTFIX),
            E::If {
                cond, then, els, ..
            } => {
                // Only a source operator can use this spelling. An explicit
                // if with a constant arm must remain an if, including
                // when it follows an else.
                let syntax = self.item.file.parsed.tree.node(e.node.0);
                if syntax.kind() == Kind::BinExpr
                    && then.stmts.is_empty()
                    && let (Some(tail), Some(other)) = (then.tail.as_deref(), els.as_deref())
                {
                    // The syntax tree stores each punctuation mark separately.
                    let mut tokens = syntax.children().filter(|n| n.is_token()).map(|n| n.kind());
                    let op = match (tokens.next(), tokens.next(), tokens.next()) {
                        (Some(Kind::Amp), Some(Kind::Amp), None)
                            if matches!(other.kind, E::Lit(Lit::Bool(false))) =>
                        {
                            Some(("&&", tail))
                        }
                        (Some(Kind::Pipe), Some(Kind::Pipe), None)
                            if matches!(tail.kind, E::Lit(Lit::Bool(true))) =>
                        {
                            Some(("||", other))
                        }
                        _ => None,
                    };
                    if let Some((op, rhs)) = op {
                        let value = format!(
                            "{} {op} {}",
                            self.expr(cond, COMPARE)?,
                            self.expr(rhs, COMPARE)?
                        );
                        return Ok(if min > ASSIGN {
                            format!("({value})")
                        } else {
                            value
                        });
                    }
                }
                let mut value = format!("if {} {}", self.expr(cond, 0)?, self.block(then)?);
                if let Some(els) = els {
                    let alternative = self.expr(els, 0)?;
                    if matches!(els.kind, E::Block(_)) || alternative.starts_with("if ") {
                        value += &format!(" else {alternative}");
                    } else {
                        value += &format!(" else {{ {alternative} }}");
                    }
                }
                (value, ASSIGN)
            }
            E::While {
                cond,
                body,
                label: None,
                els: None,
                ..
            } => (
                format!("while {} {}", self.expr(cond, 0)?, self.block(body)?),
                ASSIGN,
            ),
            E::Break {
                label: None,
                value: None,
                ..
            } => ("break".into(), ASSIGN),
            E::Return(Some(v)) => (format!("return {}", self.expr(v, 0)?), ASSIGN),
            E::Return(None) => ("return".into(), ASSIGN),
            E::Giving { value, entries }
                if entries
                    .iter()
                    .all(|en| matches!(en, Entry::Hole | Entry::Given(_))) =>
            {
                return self.expr(value, min);
            }
            _ => {
                return Err(format!(
                    "unsupported expression `{}`",
                    self.item.written(e.node).lines().next().unwrap_or("")
                ));
            }
        };
        let node = self.item.file.parsed.tree.node(e.node.0);
        let grouped = matches!(e.kind, E::Prim { .. } | E::Cast { .. })
            && (node.kind() == Kind::ParenExpr
                || node.parent().is_some_and(|n| n.kind() == Kind::ParenExpr));
        if precedence < min || grouped || (precedence == CAST && matches!(min, 3 | 7)) {
            text = format!("({text})");
        }
        Ok(text)
    }
}
