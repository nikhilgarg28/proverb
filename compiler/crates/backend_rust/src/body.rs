//! Only the resolved operation decides what Rust to write. In particular a
//! call to a user function called truncate is an ordinary call.
use crate::{Item, Result, integer, name, storage};
use proverb_syntax::Kind;
use proverb_typed::{
    BindMode, Block, Entry, Expr, ExprKind as E, FnDecl, LenKey, Link, Lit, LocalId, Mode, PatKind,
    PrimOp, Stmt, Ty,
};

pub(super) struct Body<'a, 's, 't> {
    pub item: &'a mut Item<'s, 't>,
    pub fun: &'s FnDecl,
    pub loans: Vec<Mode>,
    pub used: Vec<bool>,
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
            out += "crate::testing::strict();\n";
        }
        for stmt in &block.stmts {
            let node = match stmt {
                Stmt::Expr(e) => e.node,
                Stmt::Let { pat, .. } => pat.node,
            };
            let syntax = self.item.file.parsed.tree.node(node.0);
            let span = crate::written(
                self.item.file,
                syntax
                    .parent()
                    .filter(|n| n.kind() == Kind::LetStmt)
                    .unwrap_or(syntax)
                    .span(),
            );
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
                    if matches!(
                        pat.kind,
                        PatKind::Wild | PatKind::Tuple(_) | PatKind::Struct { .. }
                    ) {
                        let pattern = self.pattern(pat)?;
                        let value = self.expr(e, 0)?;
                        out += &format!("let {pattern} = {value};");
                        self.item.comments.finish(span.end, &mut out, start);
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
                    let mut ty = String::new();
                    let end = self.item.span(pat.node).end as usize;
                    if self.item.comments.text[end..].trim_start().starts_with(':') {
                        ty = format!(": {}{}", crate::sigil(loan), self.item.ty(pat.ty)?);
                    }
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
                    if !matches!(
                        e.kind,
                        E::If { .. }
                            | E::While { .. }
                            | E::For { .. }
                            | E::Loop { .. }
                            | E::Block(_)
                    ) {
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

    fn pattern(&self, p: &proverb_typed::Pat) -> Result<String> {
        match &p.kind {
            PatKind::Wild => Ok("_".into()),
            PatKind::Bind {
                local,
                mode: BindMode::ByValue,
                sub: None,
            } => {
                let mutable = if self.fun.locals[local.0 as usize].mutable {
                    "mut "
                } else {
                    ""
                };
                Ok(format!("{mutable}{}", self.local(*local)?))
            }
            PatKind::Tuple(ps) if ps.len() > 1 => {
                let fields = ps
                    .iter()
                    .map(|p| self.pattern(p))
                    .collect::<Result<Vec<_>>>()?;
                Ok(format!("({})", fields.join(", ")))
            }
            PatKind::Struct { fields, rest } => {
                let ty = self.item.ty(p.ty)?;
                let mut bindings = Vec::new();
                for (field, pat) in fields {
                    let field = name(field)?;
                    let binding = self.pattern(pat)?;
                    bindings.push(if binding == field {
                        binding
                    } else {
                        format!("{field}: {binding}")
                    });
                }
                if *rest {
                    bindings.push("..".to_owned());
                }
                Ok(format!("{ty} {{ {} }}", bindings.join(", ")))
            }
            _ => Err("unsupported binding pattern".into()),
        }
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
        let n = match self.item.decl.ty(b.ty) {
            // The method's own parentheses group its one argument.
            Ty::Int(proverb_typed::IntTy::U32) => self.expression(b, 0, false)?,
            Ty::Int(t) if integer(*t).starts_with('u') => {
                let count = self.expr(b, CAST)?;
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

    fn receiver(&mut self, e: &Expr) -> Result<String> {
        if let E::Borrow { place, .. } = &e.kind {
            self.expr(place, POSTFIX)
        } else {
            self.expr(e, POSTFIX)
        }
    }

    fn expr(&mut self, e: &Expr, min: u8) -> Result<String> {
        self.expression(e, min, true)
    }

    fn expression(&mut self, e: &Expr, min: u8, preserve_group: bool) -> Result<String> {
        let item = self.item.decl;
        let (mut text, precedence) = match &e.kind {
            E::Local(id) => {
                self.used[id.0 as usize] = true;
                (self.local(*id)?.to_owned(), POSTFIX)
            }
            E::Use { place, .. } => return self.expr(place, min),
            E::Borrow { mode, place } => {
                if (matches!(item.ty(place.ty), Ty::Slice(_))
                    || crate::host::object(item, place.ty, self.item.records).is_some())
                    && matches!(place.kind, E::Call { .. })
                {
                    return self.expr(place, min);
                }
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
            E::Repeat {
                value,
                len: LenKey::Lit(n),
            } if matches!(item.ty(value.ty), Ty::Int(_)) => {
                (format!("[{}; {n}]", self.expr(value, 0)?), POSTFIX)
            }
            E::Tuple(values) if values.len() > 1 => {
                let values = values
                    .iter()
                    .map(|v| self.expr(v, 0))
                    .collect::<Result<Vec<_>>>()?;
                (format!("({})", values.join(", ")), POSTFIX)
            }
            E::Lit(Lit::Unit) => ("()".into(), POSTFIX),
            E::Lit(Lit::Int(value)) => {
                let Ty::Int(int) = item.ty(e.ty) else {
                    return Err("non-machine integer".into());
                };
                let raw = self.item.written(e.node).trim();
                if self.item.constants.agrees(raw, integer(*int), value) {
                    return Ok(raw.to_owned());
                }
                if raw.starts_with("b'")
                    && matches!(int, proverb_typed::IntTy::U8)
                    && proverb_syntax::lex::character_value(raw)
                        .is_some_and(|v| v.to_string() == *value)
                {
                    return Ok(raw.to_owned());
                }
                if let Some(magnitude) = raw.strip_prefix('-')
                    && value.starts_with('-')
                    && magnitude.bytes().all(|b| b.is_ascii_digit() || b == b'_')
                    && raw.replace('_', "") == *value
                {
                    let number = format!("{raw}{}", integer(*int));
                    return Ok(if min > PREFIX {
                        format!("({number})")
                    } else {
                        number
                    });
                }
                // A folded expression is not itself a literal.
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
                if (matches!(item.ty(base.ty), Ty::Slice(_))
                    || storage::vector(item, base.ty, self.item.records).is_some())
                    && matches!(item.ty(index.ty), Ty::Int(proverb_typed::IntTy::Usize)) =>
            {
                (
                    format!("{}[{}]", self.expr(base, POSTFIX)?, self.expr(index, 0)?),
                    POSTFIX,
                )
            }
            E::IndexRange {
                base, start, end, ..
            } if matches!(item.ty(base.ty), Ty::Slice(_) | Ty::Array { .. }) => {
                let base = self.expr(base, POSTFIX)?;
                let lo = start
                    .as_ref()
                    .map(|e| self.expr(e, 0))
                    .transpose()?
                    .unwrap_or_default();
                let hi = end
                    .as_ref()
                    .map(|e| self.expr(e, 0))
                    .transpose()?
                    .unwrap_or_default();
                (format!("{base}[{lo}..{hi}]"), POSTFIX)
            }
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
                    if needs.iter().any(|n| matches!(n, Entry::Perm { ty, mode, .. } if !crate::host::shared_root(item,*mode,*ty))) {
                        return Err(format!("permission on call to {path}"));
                    }
                    let target = match self.item.imports.spelling(self.item.written(e.node), path) {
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
                        ("ops", "abort", []) => ("std::process::abort()".into(), POSTFIX),
                        ("result::Result", "or_abort", [result]) => (
                            format!(
                                "crate::proverb_storage::or_abort({})",
                                self.expr(result, 0)?
                            ),
                            POSTFIX,
                        ),
                        ("result::Result", "is_err", [result]) => {
                            (format!("{}.is_err()", self.receiver(result)?), POSTFIX)
                        }
                        ("vec::Vec", "new", [])
                            if storage::vector(item, e.ty, self.item.records).is_some() =>
                        {
                            ("Vec::new()".into(), POSTFIX)
                        }
                        ("vec::Vec", "len" | "clear" | "as_slice", [v])
                            if storage::vector(item, v.ty, self.item.records).is_some() =>
                        {
                            (format!("{}.{method}()", self.receiver(v)?), POSTFIX)
                        }
                        ("vec::Vec", "at", [v, i])
                        | ("ops::Index", "index", [v, i])
                        | ("ops::IndexMut", "index_mut", [v, i])
                            if storage::vector(item, v.ty, self.item.records).is_some()
                                && matches!(
                                    item.ty(i.ty),
                                    Ty::Int(proverb_typed::IntTy::Usize)
                                ) =>
                        {
                            (
                                format!("{}[{}]", self.receiver(v)?, self.expr(i, 0)?),
                                POSTFIX,
                            )
                        }
                        ("vec::Vec", "push" | "extend_from_slice", [v, x])
                            if storage::vector(item, v.ty, self.item.records).is_some() =>
                        {
                            (
                                format!(
                                    "crate::proverb_storage::try_{method}({}, {})",
                                    self.expr(v, 0)?,
                                    self.expr(x, 0)?
                                ),
                                POSTFIX,
                            )
                        }
                        ("", "$foreign.get" | "$foreign.get_mut", [v])
                            if crate::host::handle(item, v.ty, self.item.records).is_some() =>
                        {
                            return self.expr(v, min);
                        }
                        ("boxed::Box", "into_inner", [v])
                            if storage::boxed(item, v.ty, self.item.records).is_some() =>
                        {
                            (format!("*{}", self.expr(v, PREFIX)?), PREFIX)
                        }
                        ("vec::Vec", "deinit", [v])
                            if storage::vector(item, v.ty, self.item.records).is_some() =>
                        {
                            (format!("core::mem::drop({})", self.expr(v, 0)?), POSTFIX)
                        }
                        ("mem", "replace", [dest, value])
                            if storage::vector(item, value.ty, self.item.records).is_some() =>
                        {
                            (
                                format!(
                                    "core::mem::replace({}, {})",
                                    self.expr(dest, 0)?,
                                    self.expr(value, 0)?
                                ),
                                POSTFIX,
                            )
                        }
                        ("boxed::Box", "new", [x])
                            if matches!(item.ty(e.ty), Ty::Adt {args,..}
                            if args.first().is_some_and(|t| storage::boxed(item,*t,self.item.records).is_some())) =>
                        {
                            (
                                format!("crate::proverb_storage::try_box({})", self.expr(x, 0)?),
                                POSTFIX,
                            )
                        }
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
                            format!("crate::testing::check({})", self.expr(condition, 0)?),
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
                let vector_index = matches!(&place.kind, E::Call { callee, .. }
                    if item.path_of(callee.item) == "std::ops::IndexMut::index_mut");
                if !(vector_index
                    || matches!(place.kind, E::Local(_) | E::Index { .. } | E::Field { .. }))
                    || !matches!(
                        value.kind,
                        E::Local(_)
                            | E::Lit(_)
                            | E::Use { .. }
                            | E::Prim { .. }
                            | E::Call { .. }
                            | E::Cast { .. }
                            | E::Field { .. }
                            | E::If { .. }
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
                // The checked tree represents short-circuit operators
                // as conditionals. Keep that evaluation order in a chain.
                if matches!(item.ty(e.ty), Ty::Bool)
                    && then.stmts.is_empty()
                    && let (Some(tail), Some(other)) = (then.tail.as_deref(), els.as_deref())
                {
                    let joined = match (&tail.kind, &other.kind) {
                        (_, E::Lit(Lit::Bool(false))) => Some(("&&", tail)),
                        (E::Lit(Lit::Bool(true)), _) => Some(("||", other)),
                        _ => None,
                    };
                    if let Some((op, rhs)) = joined {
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
                    value += &format!(" else {}", self.expr(els, 0)?);
                }
                (value, ASSIGN)
            }
            E::Loop {
                body, label: None, ..
            } => (format!("loop {}", self.block(body)?), ASSIGN),
            E::For {
                head,
                iter: Some(_),
                label: None,
                els: None,
                step,
                body,
                ..
            } => {
                let Ty::Adt { path, .. } = item.ty(head.ty) else {
                    return Err("non-range iterator".into());
                };
                let E::Struct { fields, base: None } = &head.kind else {
                    return Err("expected a literal range".into());
                };
                let [(start, lo), (end, hi)] = fields.as_slice() else {
                    return Err("unsupported range fields".into());
                };
                if !matches!(
                    item.path_of(*path),
                    "std::range::Range" | "foundation::range::Range"
                ) || start != "start"
                    || end != "end"
                    || !matches!(item.ty(lo.ty), Ty::Int(_))
                {
                    return Err("expected a standard integer range".into());
                }
                let Link::Let { pat, .. } = &**step else {
                    return Err("unsupported range step".into());
                };
                let PatKind::Variant { variant, fields } = &pat.kind else {
                    return Err("expected Option for range step".into());
                };
                if variant != "Some" || fields.len() != 1 {
                    return Err("expected Some for range step".into());
                }
                (
                    format!(
                        "for {} in {}..{} {}",
                        self.pattern(&fields[0])?,
                        self.expr(lo, 0)?,
                        self.expr(hi, 0)?,
                        self.block(body)?
                    ),
                    ASSIGN,
                )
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
        if precedence < min
            || (preserve_group && self.grouped(e))
            || (precedence == CAST && matches!(min, 3 | 7))
        {
            text = format!("({text})");
        }
        Ok(text)
    }

    fn grouped(&self, e: &Expr) -> bool {
        let node = self.item.file.parsed.tree.node(e.node.0);
        matches!(e.kind, E::Prim { .. } | E::Cast { .. })
            && (node.kind() == Kind::ParenExpr
                || node.parent().is_some_and(|n| n.kind() == Kind::ParenExpr))
    }
}
