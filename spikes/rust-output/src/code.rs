//! Statements and expressions.
//!
//! Proverb has places where Rust has references: a parameter `x: &T` is a
//! place of type `T`, read as `x`. So each expression is printed in one of
//! three ways: its value, the place it names, or a reference to that place.

use proverb_syntax::{Kind, Span};
use proverb_typed::{
    Arm, BindMode, Block, Callee, DeclKind, Expr, ExprKind, FnDecl, IntTy, Link, Lit, LocalId,
    Mode, Pat, PatKind, PrimOp, Role, Stmt, Ty, TyId,
};

use crate::items::{Source, positional, source};
use crate::names::{StdFn, ident, operator, std_fn};
use crate::types::{Cx, int_name, sigil, tuple, unmarked};
use crate::world::R;

/// How tightly the outermost form of a printed expression binds.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Binds {
    Loosest,
    Assign,
    Range,
    Or,
    And,
    Compare,
    BitOr,
    BitXor,
    BitAnd,
    Shift,
    Sum,
    Product,
    Cast,
    Prefix,
    Postfix,
}

struct Text(String, Binds);

impl Text {
    fn atom(text: impl Into<String>) -> Text {
        Text(text.into(), Binds::Postfix)
    }

    /// The text where something at least as tight as `at` must stand.
    fn at(self, at: Binds) -> String {
        if self.1 < at {
            format!("({})", self.0)
        } else {
            self.0
        }
    }
}

pub struct Code<'c, 'w> {
    pub cx: &'c mut Cx<'w>,
    f: &'c FnDecl,
    source: Source<'w>,
    /// The locals that are references in Rust.
    refs: Vec<Option<Mode>>,
    /// The next comment to place.
    comment: usize,
    /// Whether nothing around the expression fixes a literal's type.
    free: bool,
    pub in_test: bool,
}

impl<'c, 'w> Code<'c, 'w> {
    pub fn new(cx: &'c mut Cx<'w>, f: &'c FnDecl) -> Self {
        let mut refs = vec![None; f.locals.len()];
        for p in &f.params {
            refs[p.local.0 as usize] = (p.mode != Mode::Val).then_some(p.mode);
        }
        let source = source(cx.world, cx.decl);
        Code {
            in_test: cx.test,
            cx,
            f,
            refs,
            comment: 0,
            free: false,
            source,
        }
    }

    pub fn body(&mut self, body: &Block) -> R<String> {
        let start = self.span(body.node.0).start;
        self.comment = self.source.comments.partition_point(|c| c.start < start);
        self.block(body, self.f.ret_mode)
    }

    fn span(&self, node: u32) -> Span {
        let file = self
            .cx
            .world
            .resolved
            .world
            .file(proverb_resolve::FileId(self.cx.decl.file));
        file.parsed.tree.node(node).span()
    }

    fn unsupported<T>(&self, e: &Expr, what: impl std::fmt::Display) -> R<T> {
        Err(format!(
            "line {}: {what}",
            self.cx.world.line(self.cx.decl, e.node.0)
        ))
    }

    fn ghost(&self, ty: TyId) -> bool {
        self.cx.world.ghost(self.cx.decl, ty)
    }

    /// Whether the expression's value is there only for proofs. Computing
    /// it may still do something: see `effect`.
    fn is_ghost(&self, e: &Expr) -> bool {
        e.role != Role::Runtime || self.ghost(e.ty) || self.erased(e)
    }

    /// A call the compiler leaves out of the program, such as a step that
    /// only moves permissions.
    fn erased(&self, e: &Expr) -> bool {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return false;
        };
        let f = self.cx.world.runtime_fn(self.cx.path(callee.item));
        f.is_some_and(|f| f.attrs.erase || f.attrs.erased)
    }

    fn name(&self, local: LocalId) -> String {
        ident(&self.f.locals[local.0 as usize].name)
    }

    fn reference(&self, local: LocalId) -> Option<Mode> {
        self.refs[local.0 as usize]
    }

    // Comments.

    /// The comments before `at`, each on its line.
    fn comments_before(&mut self, at: u32) -> String {
        let mut out = String::new();
        while let Some(c) = self
            .source
            .comments
            .get(self.comment)
            .filter(|c| c.start < at)
        {
            out.push_str(&self.source.text[c.start as usize..c.end as usize]);
            out.push('\n');
            self.comment += 1;
        }
        out
    }

    /// A comment on the line where a statement ended.
    fn comment_after(&mut self, end: u32) -> String {
        match self.source.comments.get(self.comment) {
            Some(c)
                if c.start >= end
                    && !self.source.text[end as usize..c.start as usize].contains('\n') =>
            {
                self.comment += 1;
                format!(" {}", &self.source.text[c.start as usize..c.end as usize])
            }
            _ => String::new(),
        }
    }

    // Blocks.

    fn block(&mut self, b: &Block, want: Mode) -> R<String> {
        let mut out = String::from("{\n");
        for s in &b.stmts {
            let (start, end) = self.extent(s);
            let before = self.comments_before(start);
            match self.stmt(s, b.tail.as_deref())? {
                Some(s) => {
                    out.push_str(&before);
                    out.push_str(&s);
                    out.push_str(&self.comment_after(end));
                    out.push('\n');
                }
                // a comment on a proof goes with it
                None => {
                    self.comments_before(end);
                    self.comment_after(end);
                }
            }
        }
        if let Some(tail) = &b.tail {
            let span = self.span(tail.node.0);
            let before = self.comments_before(span.start);
            if self.is_ghost(tail) {
                if let Some(call) = self.effect(tail)? {
                    out.push_str(&format!("{before}{call};\n"));
                }
            } else if !matches!(tail.kind, ExprKind::Lit(Lit::Unit)) {
                out.push_str(&before);
                out.push_str(&self.want(tail, want)?.0);
                out.push_str(&self.comment_after(span.end));
                out.push('\n');
            }
        }
        let end = self.span(b.node.0).end;
        if b.tail.is_none() {
            out.push_str(&self.comments_before(end));
        }
        out.push('}');
        Ok(out)
    }

    fn extent(&self, s: &Stmt) -> (u32, u32) {
        match s {
            Stmt::Let { pat, init, els, .. } => {
                let end = match (els, init) {
                    (Some(b), _) => b.node.0,
                    (None, Some(e)) => e.node.0,
                    (None, None) => pat.node.0,
                };
                (self.span(pat.node.0).start, self.span(end).end)
            }
            Stmt::Expr(e) => (self.span(e.node.0).start, self.span(e.node.0).end),
        }
    }

    /// A statement, or none when it is only a proof.
    fn stmt(&mut self, s: &Stmt, tail: Option<&Expr>) -> R<Option<String>> {
        match s {
            Stmt::Expr(e) => {
                if self.is_ghost(e) {
                    return Ok(self.effect(e)?.map(|call| format!("{call};")));
                }
                match &e.kind {
                    ExprKind::Lit(Lit::Unit) => return Ok(None),
                    ExprKind::Assign { place, value } if self.ghost(place.ty) => {
                        return Ok(self.effect(value)?.map(|call| format!("{call};")));
                    }
                    // it was there for its proofs
                    ExprKind::If { then, .. } if self.idle(e) && !then.stmts.is_empty() => {
                        return Ok(None);
                    }
                    _ => {}
                }
                let text = self.value(e)?.0;
                let closed = matches!(
                    e.kind,
                    ExprKind::If { .. }
                        | ExprKind::IfLet { .. }
                        | ExprKind::Match { .. }
                        | ExprKind::Block(_)
                        | ExprKind::Loop { .. }
                        | ExprKind::While { .. }
                        | ExprKind::WhileLet { .. }
                        | ExprKind::For { .. }
                        | ExprKind::Using { .. }
                ) && text.ends_with('}')
                    && matches!(self.cx.decl.ty(e.ty), Ty::Never | Ty::Tuple(_));
                Ok(Some(if closed { text } else { format!("{text};") }))
            }
            Stmt::Let { pat, init, els, .. } => {
                if self.ghost(pat.ty) {
                    return match init {
                        Some(init) => Ok(self.effect(init)?.map(|call| format!("{call};"))),
                        None => Ok(None),
                    };
                }
                // A direct return fixes the type of this binding, as does
                // a written annotation. Other inferred locals stay conservative.
                let end = self.span(pat.node.0).end as usize;
                let annotated = self.source.text[end..].trim_start().starts_with(':');
                let returned = matches!((&pat.kind,tail.map(|e| &unused(e).kind)),
                    (PatKind::Bind {local,..},Some(ExprKind::Local(l))) if local == l);
                let init = match init {
                    Some(init) => format!(
                        " = {}",
                        self.with_free(!annotated && !returned, |c| c.scrutinee(init, &[pat]))?
                            .0
                    ),
                    None => String::new(),
                };
                let annotated = annotated || init.is_empty();
                let reference = binds_reference(pat);
                let ty = if annotated {
                    format!(": {}{}", sigil(reference), self.cx.ty(pat.ty)?)
                } else {
                    String::new()
                };
                let text = self.pat(pat, false)?.unwrap_or("_".into());
                let els = match els {
                    Some(els) => format!(" else {}", self.block(els, Mode::Val)?),
                    None => String::new(),
                };
                Ok(Some(format!("let {text}{ty}{init}{els};")))
            }
        }
    }

    /// What is left of an expression whose value only proofs use: what it
    /// runs on the way, such as a call or an assignment in a branch.
    fn effect(&mut self, e: &Expr) -> R<Option<String>> {
        if self.idle(e) {
            return Ok(None);
        }
        Ok(Some(match &e.kind {
            ExprKind::Block(b) => self.block(b, Mode::Val)?,
            ExprKind::Using { .. } => self.using(e, Mode::Val)?.0,
            ExprKind::If { .. }
            | ExprKind::IfLet { .. }
            | ExprKind::Match { .. }
            | ExprKind::Giving { .. } => self.control(e, Mode::Val)?.0,
            _ => self.value(e)?.0,
        }))
    }

    /// Whether nothing is left to run once proofs are gone.
    fn idle(&self, e: &Expr) -> bool {
        if e.role != Role::Runtime || self.erased(e) {
            return true;
        }
        match &e.kind {
            ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Static(_) | ExprKind::Hole => true,
            ExprKind::Field { base, .. } | ExprKind::Len { base } | ExprKind::Deref(base) => {
                self.idle(base)
            }
            ExprKind::Use { place, .. } | ExprKind::Borrow { place, .. } => self.idle(place),
            ExprKind::Index {
                base,
                index,
                via: None,
                ..
            } => self.idle(base) && self.idle(index),
            ExprKind::Prim { args, .. } | ExprKind::Tuple(args) => {
                args.iter().all(|a| self.idle(a))
            }
            ExprKind::Struct { fields, base: None } => fields.iter().all(|(_, f)| self.idle(f)),
            ExprKind::Variant { fields, .. } => fields.iter().all(|f| self.idle(f)),
            ExprKind::Transport { value, .. } | ExprKind::Giving { value, .. } => self.idle(value),
            ExprKind::Assign { place, value } => self.ghost(place.ty) && self.idle(value),
            ExprKind::Block(b) => self.idle_block(b),
            ExprKind::If {
                cond, then, els, ..
            } => {
                self.idle(cond)
                    && self.idle_block(then)
                    && els.as_ref().is_none_or(|e| self.idle(e))
            }
            ExprKind::Match { scrutinee, arms } => {
                self.idle(scrutinee) && arms.iter().all(|a| a.guard.is_none() && self.idle(&a.body))
            }
            // a call of `std` with only a proof to give is a lemma
            ExprKind::Call { callee, args, .. } => {
                self.ghost(e.ty)
                    && self.cx.path(callee.item).starts_with("std::")
                    && args.iter().all(|a| self.idle(a))
            }
            _ => false,
        }
    }

    fn idle_block(&self, b: &Block) -> bool {
        b.tail.as_ref().is_none_or(|t| self.idle(t))
            && b.stmts.iter().all(|s| match s {
                Stmt::Expr(e) => self.idle(e),
                Stmt::Let { init, els, .. } => {
                    els.is_none() && init.as_ref().is_none_or(|e| self.idle(e))
                }
            })
    }

    // The three ways to print an expression.

    /// In a position whose own type is not known from around it.
    fn freely<T>(&mut self, print: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_free(true, print)
    }

    fn with_free<T>(&mut self, free: bool, print: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = std::mem::replace(&mut self.free, free);
        let out = print(self);
        self.free = outer;
        out
    }

    /// A value, or a reference where a function or block yields a place.
    fn want(&mut self, e: &Expr, want: Mode) -> R<Text> {
        if want == Mode::Val {
            self.value(e)
        } else {
            self.refer(e, want)
        }
    }

    fn refer(&mut self, e: &Expr, mode: Mode) -> R<Text> {
        match &e.kind {
            ExprKind::Call { callee, args, .. }
                if matches!(
                    self.cx.path(callee.item),
                    "$foreign.get" | "$foreign.get_mut"
                ) =>
            {
                self.refer(unborrowed(&args[0]), mode)
            }
            ExprKind::Local(l) if self.reference(*l).is_some() => Ok(Text::atom(self.name(*l))),
            ExprKind::Borrow { place, .. } => self.refer(place, mode),
            ExprKind::Lit(Lit::Str(_)) => self.value(e),
            ExprKind::Deref(base) => self.refer(base, mode),
            // a `Ref` is the reference already
            ExprKind::Call { callee, args, .. }
                if matches!(self.reached(callee), Some(StdFn::Through))
                    && self.held(unborrowed(&args[0]).ty) == Some(mode) =>
            {
                if mode == Mode::Mut {
                    let place = self.place(e)?.at(Binds::Prefix);
                    return Ok(Text(format!("&mut {place}"), Binds::Prefix));
                }
                self.value(unborrowed(&args[0]))
            }
            ExprKind::Call { callee, args, .. }
                if matches!(self.reached(callee), Some(StdFn::Through))
                    && matches!(self.cx.decl.ty(e.ty), Ty::Slice(_)) =>
            {
                self.refer(unborrowed(&args[0]), mode)
            }
            ExprKind::Call { callee, args, .. }
                if self.yields_place(callee)
                    || matches!(
                        self.cx.path(callee.item),
                        "std::vec::Vec::as_slice" | "std::vec::Vec::as_mut_slice"
                    ) =>
            {
                self.call(e, callee, args)
            }
            ExprKind::Block(_)
            | ExprKind::If { .. }
            | ExprKind::IfLet { .. }
            | ExprKind::Match { .. }
            | ExprKind::Giving { .. } => self.control(e, mode),
            _ if matches!(self.cx.decl.ty(e.ty), Ty::Never) => self.value(e),
            _ => Ok(Text(
                format!("{}{}", sigil(mode), self.place(e)?.at(Binds::Prefix)),
                Binds::Prefix,
            )),
        }
    }

    fn place(&mut self, e: &Expr) -> R<Text> {
        Ok(match &e.kind {
            ExprKind::Local(l) => match self.reference(*l) {
                Some(_) => Text(format!("*{}", self.name(*l)), Binds::Prefix),
                None => Text::atom(self.name(*l)),
            },
            ExprKind::Static(path) => {
                let path = self.cx.path(*path).to_string();
                Text::atom(self.cx.item(&path)?)
            }
            ExprKind::Field { base, field } => {
                let field = self.field(base.ty, field);
                Text::atom(format!("{}.{field}", self.receiver(base)?))
            }
            ExprKind::Index { base, index, .. } => {
                let index = self.with_free(false, |c| c.value(index))?.0;
                Text::atom(format!("{}[{index}]", self.receiver(base)?))
            }
            ExprKind::IndexRange {
                base, start, end, ..
            } => {
                let mut bound = |e: &Option<Box<Expr>>| match e {
                    Some(e) => self.with_free(false, |c| Ok(c.value(e)?.at(Binds::Or))),
                    None => Ok(String::new()),
                };
                let range = format!("{}..{}", bound(start)?, bound(end)?);
                Text::atom(format!("{}[{range}]", self.receiver(base)?))
            }
            ExprKind::Deref(base) => self.place(base)?,
            ExprKind::Call { callee, args, .. } if self.reached(callee).is_some() => {
                self.reach(callee, args)?
            }
            ExprKind::Call { callee, args, .. } if self.yields_place(callee) => Text(
                format!("*{}", self.call(e, callee, args)?.at(Binds::Prefix)),
                Binds::Prefix,
            ),
            ExprKind::Use { place, .. } => self.place(place)?,
            _ => self.value(e)?,
        })
    }

    /// Before a `.` or an index, where Rust goes through references itself.
    fn receiver(&mut self, e: &Expr) -> R<String> {
        match &e.kind {
            ExprKind::Local(l) => Ok(self.name(*l)),
            ExprKind::Borrow { place, .. } | ExprKind::Use { place, .. } => self.receiver(place),
            ExprKind::Deref(base) => self.receiver(base),
            ExprKind::Call { callee, args, .. }
                if matches!(self.reached(callee), Some(StdFn::Through)) =>
            {
                self.receiver(&args[0])
            }
            ExprKind::Call { callee, args, .. } if self.yields_place(callee) => {
                Ok(self.call(e, callee, args)?.at(Binds::Postfix))
            }
            _ => Ok(self.freely(|c| c.place(e))?.at(Binds::Postfix)),
        }
    }

    /// The matched expression: a reference if a binding is one.
    fn scrutinee(&mut self, e: &Expr, pats: &[&Pat]) -> R<Text> {
        let mode = pats
            .iter()
            .map(|p| binds_reference(p))
            .fold(Mode::Val, |a, b| match (a, b) {
                (Mode::Mut, _) | (_, Mode::Mut) => Mode::Mut,
                (Mode::Shr, _) | (_, Mode::Shr) => Mode::Shr,
                _ => Mode::Val,
            });
        if mode == Mode::Val {
            return self.value(e);
        }
        // to bind a `&mut` whole would move it
        let whole = pats.iter().any(|p| matches!(p.kind, PatKind::Bind { .. }));
        match &unborrowed(e).kind {
            ExprKind::Local(l) if whole && self.reference(*l) == Some(Mode::Mut) => Ok(Text(
                format!("{}*{}", sigil(mode), self.name(*l)),
                Binds::Prefix,
            )),
            _ => self.refer(e, mode),
        }
    }

    /// The name of a field, counting only the ones Rust has.
    fn field(&self, base: TyId, field: &str) -> String {
        let Ok(index) = field.parse::<usize>() else {
            return ident(field);
        };
        let ghosts = match self.cx.decl.ty(base) {
            Ty::Tuple(parts) | Ty::Dependent { parts, .. } => {
                parts[..index].iter().filter(|&&p| self.ghost(p)).count()
            }
            Ty::Adt { path, .. } => match self.cx.world.struct_decl(self.cx.path(*path)) {
                Some((d, s)) => s.fields[..index]
                    .iter()
                    .filter(|f| self.cx.world.ghost(d, f.ty))
                    .count(),
                None => 0,
            },
            _ => 0,
        };
        (index - ghosts).to_string()
    }

    fn values(&mut self, list: &[Expr]) -> R<Vec<String>> {
        let mut out = Vec::new();
        for e in list {
            if !self.is_ghost(e) {
                out.push(self.value(e)?.0);
            }
        }
        Ok(out)
    }

    fn value(&mut self, e: &Expr) -> R<Text> {
        let mut value = self.bare_value(e)?;
        // Source parentheses are separate nodes in the parsed tree.
        // Enclose the translated operation, never paste the source expression.
        if matches!(e.kind, ExprKind::Prim { .. } | ExprKind::If { .. }) {
            let file = self
                .cx
                .world
                .resolved
                .world
                .file(proverb_resolve::FileId(self.cx.decl.file));
            let node = file.parsed.tree.node(e.node.0);
            let mut parent = if node.kind() == Kind::ParenExpr {
                Some(node)
            } else {
                node.parent()
            };
            while let Some(n) = parent.filter(|n| n.kind() == Kind::ParenExpr) {
                value = Text::atom(format!("({})", value.0));
                parent = n.parent();
            }
        }
        Ok(value)
    }

    fn bare_value(&mut self, e: &Expr) -> R<Text> {
        Ok(match &e.kind {
            ExprKind::Lit(lit) => self.lit(e, lit)?,
            ExprKind::Local(_)
            | ExprKind::Static(_)
            | ExprKind::Field { .. }
            | ExprKind::Index { .. }
            | ExprKind::IndexRange { .. }
            | ExprKind::Deref(_)
            | ExprKind::Use { .. } => self.place(e)?,
            ExprKind::Call { callee, args, .. } if self.reached(callee).is_some() => {
                self.reach(callee, args)?
            }
            ExprKind::Call { callee, args, .. } if self.yields_place(callee) => Text(
                format!("*{}", self.call(e, callee, args)?.at(Binds::Prefix)),
                Binds::Prefix,
            ),
            ExprKind::Call { callee, args, .. } => self.call(e, callee, args)?,
            ExprKind::FnItem(callee) => {
                let path = self.cx.path(callee.item).to_string();
                Text::atom(self.cx.item(&path)?)
            }
            ExprKind::Len { base } => Text::atom(format!("{}.len()", self.receiver(base)?)),
            ExprKind::Borrow { mode, place } => self.refer(place, *mode)?,
            ExprKind::PlaceTuple {
                mode,
                parts,
                merged: false,
            } => {
                let mut out = Vec::new();
                for p in parts {
                    if self.is_ghost(p) {
                        continue;
                    }
                    out.push(self.refer(p, *mode)?.0);
                }
                Text::atom(tuple(&out))
            }
            ExprKind::Tuple(list) => Text::atom(tuple(&self.values(list)?)),
            ExprKind::Array(list) => Text::atom(format!("[{}]", self.values(list)?.join(", "))),
            ExprKind::Repeat { value, len } => Text::atom(format!(
                "[{}; {}]",
                self.value(value)?.0,
                crate::types::length(len)
            )),
            ExprKind::Struct { fields, base: None } => self.record(e, fields)?,
            ExprKind::Variant { variant, fields } => self.variant(e, variant, fields)?,
            ExprKind::Prim { op, args, .. } => self.prim(*op, args)?,
            ExprKind::CallPtr { f, args, .. } => {
                let f = self.value(f)?.at(Binds::Postfix);
                Text::atom(format!("{f}({})", self.values(args)?.join(", ")))
            }
            ExprKind::Transport { value, .. } => self.value(value)?,
            // the tree has one `Cast` for `as`, `to_bits`, `from_bits` and a
            // float literal; `as` between a float and an integer is no Proverb
            ExprKind::Cast { value, .. }
                if matches!(self.cx.decl.ty(e.ty), Ty::Float { .. })
                    || matches!(self.cx.decl.ty(value.ty), Ty::Float { .. }) =>
            {
                match (
                    self.cx.decl.ty(value.ty).clone(),
                    self.cx.decl.ty(e.ty).clone(),
                    &value.kind,
                ) {
                    (Ty::Int(_), Ty::Float { width }, ExprKind::Lit(Lit::Int(bits))) => {
                        let bits: u64 = bits.parse().map_err(|_| "a float")?;
                        let text = if width == 32 {
                            format!("{:?}f32", f32::from_bits(bits as u32))
                        } else {
                            format!("{:?}f64", f64::from_bits(bits))
                        };
                        Text(
                            text,
                            if bits >> (width - 1) == 1 {
                                Binds::Prefix
                            } else {
                                Binds::Postfix
                            },
                        )
                    }
                    (Ty::Int(_), Ty::Float { width }, _) => {
                        Text::atom(format!("f{width}::from_bits({})", self.value(value)?.0))
                    }
                    (Ty::Float { .. }, Ty::Int(_), _) => {
                        Text::atom(format!("{}.to_bits()", self.receiver(value)?))
                    }
                    _ => return self.unsupported(e, "a conversion between floats"),
                }
            }
            ExprKind::Cast { value, .. } => {
                let value = self.freely(|c| c.value(value))?.at(Binds::Cast);
                Text(format!("{value} as {}", self.cx.ty(e.ty)?), Binds::Cast)
            }
            ExprKind::CompoundAssign { place, op, rhs, .. } => {
                let place = self.place(place)?.0;
                let rhs = self.with_free(false, |c| c.value(rhs))?.0;
                Text(format!("{place} {}= {rhs}", operator(*op)), Binds::Assign)
            }
            ExprKind::Assign { place, value } => {
                let place = self.place(place)?.0;
                let value = self.with_free(false, |c| c.value(value))?.0;
                Text(format!("{place} = {value}"), Binds::Assign)
            }
            ExprKind::Loop { .. }
            | ExprKind::While { .. }
            | ExprKind::WhileLet { .. }
            | ExprKind::For { .. } => self.repeat(e)?,
            ExprKind::Break { label, value, .. } => {
                let label = label.as_ref().map(|l| format!(" '{l}")).unwrap_or_default();
                let value = match value {
                    Some(v) if !self.is_ghost(v) && !matches!(v.kind, ExprKind::Lit(Lit::Unit)) => {
                        format!(" {}", self.value(v)?.0)
                    }
                    _ => String::new(),
                };
                Text(format!("break{label}{value}"), Binds::Loosest)
            }
            ExprKind::Continue { label } => {
                let label = label.as_ref().map(|l| format!(" '{l}")).unwrap_or_default();
                Text(format!("continue{label}"), Binds::Loosest)
            }
            ExprKind::Return(value) => {
                let value = match value {
                    Some(v) if !self.is_ghost(v) && !matches!(v.kind, ExprKind::Lit(Lit::Unit)) => {
                        format!(" {}", self.with_free(false, |c| c.want(v, c.f.ret_mode))?.0)
                    }
                    _ => String::new(),
                };
                Text(format!("return{value}"), Binds::Loosest)
            }
            ExprKind::Abort => Text::atom("std::process::abort()"),
            ExprKind::Matches {
                scrutinee,
                pat,
                guard,
            } => {
                let value = self.scrutinee(scrutinee, &[pat])?.0;
                let pat = self.pat(pat, false)?.unwrap_or("_".into());
                let guard = match guard {
                    Some(g) => format!(" if {}", self.value(g)?.0),
                    None => String::new(),
                };
                Text::atom(format!("matches!({value}, {pat}{guard})"))
            }
            ExprKind::Block(_)
            | ExprKind::If { .. }
            | ExprKind::IfLet { .. }
            | ExprKind::Match { .. }
            | ExprKind::Giving { .. } => self.control(e, Mode::Val)?,
            ExprKind::Using { .. } => self.using(e, Mode::Val)?,
            ExprKind::Closure(c) => {
                let mut params = Vec::new();
                for p in &c.params {
                    self.refs[p.local.0 as usize] = (p.mode != Mode::Val).then_some(p.mode);
                    if !self.ghost(p.ty) {
                        params.push(format!(
                            "{}: {}{}",
                            self.name(p.local),
                            sigil(p.mode),
                            self.cx.ty(p.ty)?
                        ));
                    }
                }
                let by = if c.is_move { "move " } else { "" };
                let was_test = std::mem::replace(&mut self.in_test, false);
                let body = self.value(&c.body)?.0;
                self.in_test = was_test;
                Text(
                    format!("{by}|{}| {body}", params.join(", ")),
                    Binds::Loosest,
                )
            }
            ExprKind::Builtin { name, .. } => return self.unsupported(e, format!("`{name}!`")),
            _ => return self.unsupported(e, "an expression of the logic"),
        })
    }

    fn lit(&mut self, e: &Expr, lit: &Lit) -> R<Text> {
        Ok(Text::atom(match lit {
            Lit::Int(digits) => {
                let span = self.span(e.node.0);
                let written = &self.source.text[span.start as usize..span.end as usize];
                // In these fixtures the type checker replaces a use of
                // a file-local scalar constant with a typed literal.
                if written.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                    && written
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && self.source.node.parent().is_some_and(|list| {
                        list.children().any(|item| {
                            item.kind() == Kind::ConstItem
                                && item
                                    .child(Kind::Ident)
                                    .is_some_and(|name| name.text(self.source.text) == written)
                        })
                    })
                {
                    return Ok(Text::atom(ident(written)));
                }
                let numeral = written.starts_with(|c: char| c.is_ascii_digit())
                    && written
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_');
                let text = if numeral { written } else { digits };
                let ty = match self.cx.decl.ty(e.ty) {
                    Ty::Int(int) => int_name(*int),
                    _ => return self.unsupported(e, "a literal of this type"),
                };
                if digits.starts_with('-') {
                    return Ok(Text(format!("{digits}{ty}"), Binds::Prefix));
                }
                if self.free && ty != "i32" && !text.ends_with(ty) {
                    format!("{text}{ty}")
                } else {
                    text.to_string()
                }
            }
            Lit::Offset { .. } => return Err("a layout-dependent offset".into()),
            Lit::Float(digits) => digits.clone(),
            Lit::Bool(b) => b.to_string(),
            Lit::Char(c) => format!("{:?}", char::from_u32(*c).ok_or("a character")?),
            Lit::Str(s) => format!("{s:?}"),
            Lit::Unit => "()".into(),
        }))
    }

    fn record(&mut self, e: &Expr, fields: &[(String, Expr)]) -> R<Text> {
        let Ty::Adt { path, .. } = self.cx.decl.ty(e.ty) else {
            return self.unsupported(e, "a record of this type");
        };
        let path = self.cx.path(*path).to_string();
        if let ("std::range::Range", [(_, start), (_, end)]) = (path.as_str(), fields) {
            let literals =
                matches!(start.kind, ExprKind::Lit(_)) && matches!(end.kind, ExprKind::Lit(_));
            let (start, end) =
                self.with_free(literals, |c| Ok((c.value(start)?, c.value(end)?)))?;
            return Ok(Text(
                format!("{}..{}", start.at(Binds::Or), end.at(Binds::Or)),
                Binds::Range,
            ));
        }
        let name = self.cx.type_name(&path)?;
        let tuple = self
            .cx
            .world
            .struct_decl(&path)
            .is_some_and(|(_, s)| s.tuple);
        let mut out = Vec::new();
        for (field, value) in fields {
            if self.is_ghost(value) {
                continue;
            }
            let field = ident(field);
            // A concrete record fixes the type of a field literal.
            let inferred = self
                .cx
                .world
                .struct_decl(&path)
                .is_some_and(|(_, s)| s.type_params.is_empty());
            let value = self
                .with_free(self.free && !inferred, |c| c.value(value))?
                .0;
            out.push(if tuple || value == field {
                value
            } else {
                format!("{field}: {value}")
            });
        }
        Ok(Text::atom(if tuple {
            format!("{name}({})", out.join(", "))
        } else {
            format!("{name} {{ {} }}", out.join(", "))
        }))
    }

    /// `Enum::Variant`, and the names of its fields if they have names.
    fn variant_name(&mut self, ty: TyId, variant: &str) -> R<(String, Option<Vec<String>>)> {
        let Ty::Adt { path, .. } = self.cx.decl.ty(ty) else {
            return Err("a variant of this type".into());
        };
        let path = self.cx.path(*path).to_string();
        if path == "std::option::Option" || path == "std::result::Result" {
            return Ok((variant.to_string(), None));
        }
        let names = self.cx.world.enum_decl(&path).and_then(|(_, e)| {
            let (_, fields) = e.variants.iter().find(|(v, _)| v == variant)?;
            fields
                .iter()
                .any(|f| !positional(&f.name))
                .then(|| fields.iter().map(|f| ident(&f.name)).collect())
        });
        Ok((format!("{}::{variant}", self.cx.type_name(&path)?), names))
    }

    fn variant(&mut self, e: &Expr, variant: &str, fields: &[Expr]) -> R<Text> {
        let (name, names) = self.variant_name(e.ty, variant)?;
        let mut out = Vec::new();
        for (i, field) in fields.iter().enumerate() {
            if !self.is_ghost(field) {
                let value = self.value(field)?.0;
                out.push(match &names {
                    Some(names) if names[i] != value => format!("{}: {value}", names[i]),
                    _ => value,
                });
            }
        }
        Ok(Text::atom(match (out.is_empty(), names) {
            (true, _) => name,
            (_, Some(_)) => format!("{name} {{ {} }}", out.join(", ")),
            _ => format!("{name}({})", out.join(", ")),
        }))
    }

    fn prim(&mut self, op: PrimOp, args: &[Expr]) -> R<Text> {
        if let [a] = args {
            return Ok(Text(
                format!("{}{}", operator(op), self.value(a)?.at(Binds::Prefix)),
                Binds::Prefix,
            ));
        }
        let [a, b] = args else {
            return Err("an operator of three operands".into());
        };
        let literals = args.iter().all(|a| matches!(a.kind, ExprKind::Lit(_)));
        let compares = matches!(
            op,
            PrimOp::Eq | PrimOp::Ne | PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge
        );
        let free = literals && (self.free || compares);
        // the amount of a shift has a type of its own
        let shifts = matches!(op, PrimOp::Shl | PrimOp::Shr);
        // Proverb defines `>>` by any amount; in Rust it must be under the width
        if op == PrimOp::Shr && !self.short_shift(a, b) {
            if !matches!(self.cx.decl.ty(b.ty), Ty::Int(IntTy::U32)) {
                return Err("`>>` by an amount that is not a `u32`".into());
            }
            let a = self.with_free(true, |c| c.receiver(a))?;
            return Ok(Text::atom(format!(
                "{a}.unbounded_shr({})",
                self.with_free(false, |c| c.value(b))?.0
            )));
        }
        let (a, b) = self.with_free(free, |c| {
            Ok((c.value(a)?, c.with_free(free && !shifts, |c| c.value(b))?))
        })?;
        Ok(infix(operator(op), a, b))
    }

    /// Whether the amount of a shift is written, and under the width.
    fn short_shift(&self, a: &Expr, amount: &Expr) -> bool {
        let width = match self.cx.decl.ty(a.ty) {
            Ty::Int(IntTy::I8 | IntTy::U8) => 8,
            Ty::Int(IntTy::I16 | IntTy::U16) => 16,
            Ty::Int(IntTy::I32 | IntTy::U32) => 32,
            Ty::Int(IntTy::I128 | IntTy::U128) => 128,
            _ => 64,
        };
        matches!(&amount.kind, ExprKind::Lit(Lit::Int(n)) if n.parse::<u32>().is_ok_and(|n| n < width))
    }

    // Control.

    /// A condition or a matched value, where a `{` opens what follows.
    fn head(&mut self, text: Text) -> String {
        let mut depth = 0;
        let open = text.0.char_indices().any(|(i, c)| {
            depth += i32::from("([".contains(c)) - i32::from(")]".contains(c));
            depth == 0 && text.0[i..].starts_with(" { ")
        });
        let record = text.1 != Binds::Loosest && open;
        if record {
            format!("({})", text.0)
        } else {
            text.0
        }
    }

    fn control(&mut self, e: &Expr, want: Mode) -> R<Text> {
        Ok(match &e.kind {
            ExprKind::Giving { value, .. } => self.want(value, want)?,
            ExprKind::Block(b) => Text(self.block(b, want)?, Binds::Loosest),
            ExprKind::If {
                cond, then, els, ..
            } => {
                if let (true, true, Some(tail), Some(els)) = (
                    matches!(self.cx.decl.ty(e.ty), Ty::Bool),
                    then.stmts.is_empty(),
                    &then.tail,
                    els,
                ) {
                    if matches!(els.kind, ExprKind::Lit(Lit::Bool(false))) {
                        let (a, b) = (self.value(cond)?, self.value(tail)?);
                        return Ok(infix("&&", a, b));
                    }
                    if matches!(tail.kind, ExprKind::Lit(Lit::Bool(true))) {
                        let (a, b) = (self.value(cond)?, self.value(els)?);
                        return Ok(infix("||", a, b));
                    }
                }
                let ends = match (then.stmts.as_slice(), &then.tail) {
                    ([], Some(t)) => self.aborts(t),
                    ([Stmt::Expr(t)], None) => self.aborts(t),
                    _ => false,
                };
                if ends && els.as_ref().is_none_or(|e| self.idle(e)) {
                    if let Some(sure) = self.or_else_abort(cond)? {
                        return Ok(sure);
                    }
                }
                let cond = self.with_free(false, |c| c.value(cond))?;
                let cond = self.head(cond);
                let then = self.block(then, want)?;
                Text(
                    format!("if {cond} {then}{}", self.otherwise(els, want)?),
                    Binds::Loosest,
                )
            }
            ExprKind::IfLet {
                links, then, els, ..
            } => {
                let links = self.links(links)?;
                let then = self.block(then, want)?;
                Text(
                    format!("if {links} {then}{}", self.otherwise(els, want)?),
                    Binds::Loosest,
                )
            }
            // proofs have one form, and an impossible one none
            ExprKind::Match { scrutinee, arms } if self.is_ghost(scrutinee) => {
                match arms.as_slice() {
                    [] => Text::atom("unreachable!()"),
                    [arm] => self.want(&arm.body, want)?,
                    _ => return self.unsupported(e, "a choice made by a proof"),
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                if let Some(short) = self.question(scrutinee, arms)? {
                    return Ok(short);
                }
                if let Some(short) = self.or_abort(scrutinee, arms)? {
                    return Ok(short);
                }
                let pats: Vec<&Pat> = arms.iter().map(|a| &a.pat).collect();
                let through = pats.iter().any(|p| binds_reference(p) != Mode::Val);
                let value = self.freely(|c| c.scrutinee(scrutinee, &pats))?;
                let value = self.head(value);
                let mut out = format!("match {value} {{\n");
                for arm in arms {
                    out.push_str(&self.arm(arm, through, want)?);
                }
                out.push('}');
                Text(out, Binds::Loosest)
            }
            ExprKind::Using { .. } => self.using(e, want)?,
            _ => return self.unsupported(e, "this form of control"),
        })
    }

    /// `using x.lend() as r { .. }`: a block in which `r` is a reference.
    fn using(&mut self, e: &Expr, want: Mode) -> R<Text> {
        let ExprKind::Using {
            heads, pat, body, ..
        } = &e.kind
        else {
            return self.unsupported(e, "this form of `using`");
        };
        let mut out = Vec::new();
        for head in heads {
            out.push(self.lent(&head.place)?);
        }
        let mut start = String::new();
        if let Some(pat) = pat {
            if let Some(pat) = self.pat(pat, false)? {
                let value = if let [one] = out.as_slice() {
                    one.clone()
                } else {
                    tuple(&out)
                };
                start = format!("let {pat} = {value};\n");
            }
        }
        let body = self.block(body, want)?;
        Ok(Text(
            body.replacen("{\n", &format!("{{\n{start}"), 1),
            Binds::Loosest,
        ))
    }

    fn lent(&mut self, head: &Expr) -> R<String> {
        match &unborrowed(head).kind {
            ExprKind::Tuple(parts) | ExprKind::PlaceTuple { parts, .. } => {
                let mut out = Vec::new();
                for p in parts {
                    out.push(self.lent(p)?);
                }
                Ok(tuple(&out))
            }
            ExprKind::Call { callee, args, .. } => {
                let mode = match self.cx.path(callee.item).rsplit("::").next() {
                    Some("lend") => Mode::Shr,
                    Some("lend_mut") => Mode::Mut,
                    _ => return self.unsupported(head, "a `using` block of this type"),
                };
                let of = unborrowed(&args[0]);
                Ok(match &of.kind {
                    ExprKind::Lit(_) => self.value(of)?.0,
                    _ => self.refer(of, mode)?.0,
                })
            }
            _ => self.unsupported(head, "a `using` block of this type"),
        }
    }

    /// `e?`, which the compiler writes out as a `match`.
    fn question(&mut self, scrutinee: &Expr, arms: &[Arm]) -> R<Option<Text>> {
        let ExprKind::Call { callee, args, .. } = &scrutinee.kind else {
            return Ok(None);
        };
        if self.cx.path(callee.item) != "std::ops::Try::branch" {
            return Ok(None);
        }
        if !arms.iter().any(|a| returns(&a.body)) {
            return self.unsupported(scrutinee, "`?` in a `try` block");
        }
        Ok(Some(Text::atom(format!(
            "{}?",
            self.value(&args[0])?.at(Binds::Postfix)
        ))))
    }

    /// Reserve fallibly even on the aborting path. The fixture vectors
    /// hold bytes or integers, so element copies cannot call user code.
    fn sure(&mut self, call: &Expr) -> R<Option<Text>> {
        let ExprKind::Call { callee, args, .. } = &unused(call).kind else {
            return Ok(None);
        };
        Ok(match self.cx.path(callee.item) {
            path @ ("std::vec::Vec::push" | "std::vec::Vec::extend_from_slice") => {
                let name = path.rsplit("::").next().unwrap_or_default().to_string();
                self.cx.uses.name("proverb_support::TryPush");
                let or_abort = self.cx.uses.name("crate::runtime::or_abort");
                Some(Text::atom(format!(
                    "{or_abort}({}.try_{name}({}))",
                    self.receiver(&args[0])?,
                    self.value(&args[1])?.0
                )))
            }
            "std::boxed::Box::new" => {
                Some(Text::atom(format!("Box::new({})", self.value(&args[0])?.0)))
            }
            _ => None,
        })
    }

    /// `if v.push(x).is_err() { abort() }`
    fn or_else_abort(&mut self, cond: &Expr) -> R<Option<Text>> {
        match &unused(cond).kind {
            ExprKind::Call { callee, args, .. }
                if self.cx.path(callee.item) == "std::result::Result::is_err" =>
            {
                self.sure(unborrowed(&args[0]))
            }
            _ => Ok(None),
        }
    }

    fn or_abort(&mut self, scrutinee: &Expr, arms: &[Arm]) -> R<Option<Text>> {
        let ExprKind::Call { callee, .. } = &scrutinee.kind else {
            return Ok(None);
        };
        let path = self.cx.path(callee.item).to_string();
        let [ok, err] = arms else {
            return Ok(None);
        };
        let (ok, err) = if matches!(&ok.pat.kind, PatKind::Variant { variant, .. } if variant == "Err")
        {
            (err, ok)
        } else {
            (ok, err)
        };
        let ends = matches!(&err.pat.kind, PatKind::Variant { variant, .. } if variant == "Err")
            && self.aborts(&err.body);
        let PatKind::Variant { fields, .. } = &ok.pat.kind else {
            return Ok(None);
        };
        if !ends {
            return Ok(None);
        }
        let same = match (&fields[0].kind, &unused(&ok.body).kind) {
            (PatKind::Bind { local, .. }, ExprKind::Local(l)) => local == l,
            _ => false,
        };
        Ok(match path.as_str() {
            "std::vec::Vec::push" | "std::vec::Vec::extend_from_slice" if self.idle(&ok.body) => {
                self.sure(scrutinee)?
            }
            "std::boxed::Box::new" if same => self.sure(scrutinee)?,
            _ => None,
        })
    }

    fn aborts(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Abort => true,
            ExprKind::Call { callee, .. } => self.cx.path(callee.item) == "std::ops::abort",
            ExprKind::Block(b) => match (b.stmts.as_slice(), &b.tail) {
                ([], Some(t)) => self.aborts(t),
                ([Stmt::Expr(e)], None) => self.aborts(e),
                _ => false,
            },
            _ => false,
        }
    }

    /// The mode of the reference that a `Ref` or a `RefMut` is.
    fn held(&self, ty: TyId) -> Option<Mode> {
        let Ty::Adt { path, .. } = self.cx.decl.ty(ty) else {
            return None;
        };
        match self.cx.path(*path) {
            "std::lifetime::Ref" | "rust::Str" | "rust::Bytes" => Some(Mode::Shr),
            "std::lifetime::RefMut" => Some(Mode::Mut),
            _ => None,
        }
    }

    /// A function of `std` whose result Rust writes as a place.
    fn reached(&self, callee: &Callee) -> Option<StdFn> {
        // `$ref.deref` is how the compiler names a `Ref`'s own
        let path = self.cx.path(callee.item);
        if path.starts_with("$ref")
            || matches!(
                unmarked(path).as_str(),
                "rust::Str::get" | "rust::Bytes::get"
            )
        {
            return Some(StdFn::Through);
        }
        std_fn(self.cx.path(callee.item)).filter(|f| matches!(f, StdFn::Through | StdFn::Element))
    }

    fn reach(&mut self, callee: &Callee, args: &[Expr]) -> R<Text> {
        let args: Vec<&Expr> = args.iter().filter(|a| !self.is_ghost(a)).collect();
        Ok(match self.reached(callee) {
            Some(StdFn::Element) => {
                let index = self.with_free(false, |c| c.value(args[1]))?.0;
                Text::atom(format!("{}[{index}]", self.receiver(args[0])?))
            }
            _ => {
                let of = unborrowed(args[0]);
                Text(
                    format!("*{}", self.place(of)?.at(Binds::Prefix)),
                    Binds::Prefix,
                )
            }
        })
    }

    fn arm(&mut self, arm: &Arm, through: bool, want: Mode) -> R<String> {
        let start = self.span(arm.pat.node.0).start;
        let before = self.comments_before(start);
        let pat = self.pat(&arm.pat, through)?.unwrap_or("_".into());
        let guard = match &arm.guard {
            Some(g) => format!(" if {}", self.value(g)?.0),
            None => String::new(),
        };
        let body = if self.is_ghost(&arm.body) {
            self.effect(&arm.body)?.unwrap_or("{}".into())
        } else {
            self.want(&arm.body, want)?.0
        };
        let after = self.comment_after(self.span(arm.body.node.0).end);
        Ok(format!("{before}{pat}{guard} => {body},{after}\n"))
    }

    fn otherwise(&mut self, els: &Option<Box<Expr>>, want: Mode) -> R<String> {
        let Some(els) = els else {
            return Ok(String::new());
        };
        if self.is_ghost(els)
            || matches!(self.cx.decl.ty(els.ty), Ty::Tuple(unit) if unit.is_empty())
        {
            if self.idle(els) {
                return Ok(String::new());
            }
        }
        let text = self.want(els, want)?.0;
        Ok(match els.kind {
            ExprKind::Block(_) => format!(" else {text}"),
            _ if text.starts_with("if ") => format!(" else {text}"),
            _ => format!(" else {{ {text} }}"),
        })
    }

    fn links(&mut self, links: &[Link]) -> R<String> {
        let mut out = Vec::new();
        for link in links {
            out.push(match link {
                Link::Test(test) | Link::Named { test, .. } => {
                    let test = self.value(test)?;
                    Text(self.head(Text(test.0, test.1)), test.1).at(Binds::Compare)
                }
                Link::Let { pat, value } => {
                    let through = binds_reference(pat) != Mode::Val;
                    let value = self.scrutinee(value, &[pat])?;
                    let value = Text(self.head(Text(value.0, value.1)), value.1).at(Binds::Compare);
                    format!(
                        "let {} = {value}",
                        self.pat(pat, through)?.unwrap_or("_".into())
                    )
                }
            });
        }
        Ok(out.join(" && "))
    }

    fn repeat(&mut self, e: &Expr) -> R<Text> {
        let empty = |els: &Option<Block>| {
            els.as_ref()
                .is_none_or(|b| b.stmts.is_empty() && b.tail.is_none())
        };
        let labelled = |label: &Option<String>| {
            label
                .as_ref()
                .map(|l| format!("'{l}: "))
                .unwrap_or_default()
        };
        let text = match &e.kind {
            ExprKind::Loop { label, body, .. } => {
                format!("{}loop {}", labelled(label), self.block(body, Mode::Val)?)
            }
            ExprKind::While {
                label,
                cond,
                body,
                els,
                ..
            } => {
                let cond = self.with_free(false, |c| c.value(cond))?;
                let cond = self.head(cond);
                let body = self.block(body, Mode::Val)?;
                if empty(els) {
                    format!("{}while {cond} {body}", labelled(label))
                } else {
                    let els = self.block(els.as_ref().expect("an else"), Mode::Val)?;
                    format!(
                        "{}loop {{ if {cond} {body} else {{ break {els} }} }}",
                        labelled(label)
                    )
                }
            }
            ExprKind::WhileLet {
                label,
                links,
                body,
                els,
                ..
            } => {
                let links = self.links(links)?;
                let body = self.block(body, Mode::Val)?;
                if empty(els) {
                    format!("{}while {links} {body}", labelled(label))
                } else {
                    let els = self.block(els.as_ref().expect("an else"), Mode::Val)?;
                    format!(
                        "{}loop {{ if {links} {body} else {{ break {els} }} }}",
                        labelled(label)
                    )
                }
            }
            ExprKind::For {
                label,
                head,
                iter,
                step,
                body,
                els,
                ..
            } => {
                if !empty(els) {
                    return self.unsupported(e, "`for` with `else`");
                }
                let Link::Let {
                    pat:
                        Pat {
                            kind: PatKind::Variant { fields, .. },
                            ..
                        },
                    ..
                } = &**step
                else {
                    return self.unsupported(e, "this form of `for`");
                };
                // `for` calls `into_iter` itself
                let head = match &head.kind {
                    ExprKind::Call { callee, args, .. }
                        if matches!(
                            self.cx.path(callee.item),
                            "std::iter::Consume::into_iter" | "std::iter::IntoIterator::into_iter"
                        ) =>
                    {
                        &args[0]
                    }
                    _ => head,
                };
                let head = match iter {
                    Some(_) => self.value(head)?,
                    None => self.refer(head, Mode::Mut)?,
                };
                let head = self.head(head);
                let pat = self.pat(&fields[0], false)?.unwrap_or("_".into());
                format!(
                    "{}for {pat} in {head} {}",
                    labelled(label),
                    self.block(body, Mode::Val)?
                )
            }
            _ => return self.unsupported(e, "this loop"),
        };
        Ok(Text(text, Binds::Loosest))
    }

    // Calls.

    /// Whether the call is a place in Proverb and a reference in Rust.
    fn yields_place(&self, callee: &Callee) -> bool {
        let path = self.cx.path(callee.item);
        match self.cx.world.runtime_fn(path) {
            Some(f) => f.ret_mode != Mode::Val,
            None => matches!(std_fn(path), Some(StdFn::Inside)),
        }
    }

    fn call(&mut self, e: &Expr, callee: &Callee, args: &[Expr]) -> R<Text> {
        let path = self.cx.path(callee.item).to_string();
        if path.starts_with("std::") {
            return self.std_call(e, &path, args);
        }
        let Some(decl) = self.cx.world.fn_decl(&path) else {
            return self.unsupported(e, format!("`{}`", unmarked(&path)));
        };
        let Some(f) = self.cx.world.runtime_fn(&path) else {
            return self.unsupported(e, "a logic function at run time");
        };
        let mut texts = Vec::new();
        for (arg, param) in args.iter().zip(&f.params) {
            if !self.is_ghost(arg) && !self.cx.world.ghost(decl, param.ty) {
                let generic = matches!(decl.ty(param.ty), Ty::Param(_));
                texts.push(self.with_free(generic, |c| c.value(arg))?.0);
            }
        }
        let name = ident(proverb_source_print::leaf(&unmarked(&path)));
        let owner = path
            .rsplit_once("::")
            .map(|(owner, _)| owner.to_string())
            .unwrap_or_default();
        let of_trait = f.type_params.first().is_some_and(|p| p.name == "Self");
        let own_types = |c: &mut Self| -> R<String> {
            // written only when the arguments do not fix them
            let shown = f.type_params.iter().any(|p| {
                p.name != "Self"
                    && !c.cx.ghost_param(p)
                    && !f.params.iter().any(|q| mentions(decl, q.ty, &p.name))
            });
            let outer = callee.types.len() - f.type_params.len().min(callee.types.len());
            let own = &callee.types[outer + usize::from(of_trait)..];
            Ok(if shown && !own.is_empty() {
                format!("::{}", c.cx.ty_args(own)?)
            } else {
                String::new()
            })
        };
        let takes_self = f
            .params
            .first()
            .is_some_and(|p| f.locals[p.local.0 as usize].name == "self");
        if takes_self {
            let user_type = matches!(self.cx.decl.ty(args[0].ty), Ty::Adt { path, .. } if !self.cx.path(*path).starts_with("std::"))
                || matches!(self.cx.decl.ty(args[0].ty), Ty::Param(_) | Ty::Assoc { .. });
            if of_trait {
                // the trait has to be in scope
                let name = self.cx.item(&owner)?;
                if !user_type {
                    return Ok(Text::atom(format!(
                        "{name}::{}({})",
                        ident(path.rsplit("::").next().unwrap_or_default()),
                        texts.join(", ")
                    )));
                }
            }
            let receiver = self.receiver(&args[0])?;
            return Ok(Text::atom(format!(
                "{receiver}.{name}({})",
                texts[1..].join(", ")
            )));
        }
        let head = if of_trait {
            let of = self.cx.ty(callee.types[0])?;
            let args = match self.cx.world.type_decl(&owner).map(|d| &d.kind) {
                Some(DeclKind::Trait(t)) => {
                    self.cx.ty_args(&callee.types[1..=t.type_params.len()])?
                }
                _ => String::new(),
            };
            let owner = self.cx.item(&owner)?;
            format!("<{of} as {owner}{args}>::{name}")
        } else if self.cx.world.type_decl(&owner).is_some() {
            format!("{}::{name}{}", self.cx.type_name(&owner)?, own_types(self)?)
        } else {
            format!("{}{}", self.cx.item(&path)?, own_types(self)?)
        };
        Ok(Text::atom(format!("{head}({})", texts.join(", "))))
    }

    fn std_call(&mut self, e: &Expr, path: &str, args: &[Expr]) -> R<Text> {
        let Some(known) = std_fn(path) else {
            return self.unsupported(e, format!("`{}`", unmarked(path)));
        };
        let args: Vec<&Expr> = args.iter().filter(|a| !self.is_ghost(a)).collect();
        Ok(match known {
            StdFn::Method(name) => {
                let receiver = self.receiver(args[0])?;
                let mut rest = Vec::new();
                for arg in &args[1..] {
                    rest.push(self.with_free(false, |c| c.value(arg))?.0);
                }
                Text::atom(format!("{receiver}.{name}({})", rest.join(", ")))
            }
            // the comparisons borrow, which Rust does by itself
            StdFn::Operator(op) => {
                let (a, b) = (
                    self.place(unborrowed(args[0]))?,
                    self.place(unborrowed(args[1]))?,
                );
                infix(op, a, b)
            }
            StdFn::Assign(op) => {
                let (a, b) = (self.place(unborrowed(args[0]))?.0, self.value(args[1])?.0);
                Text(format!("{a} {op} {b}"), Binds::Assign)
            }
            StdFn::Path("proverb_support::try_box") => {
                return self.unsupported(e, "fallible Box allocation");
            }
            StdFn::Path(name) => {
                let name = if name.starts_with("proverb_support") {
                    self.cx.uses.name(name)
                } else {
                    name.to_string()
                };
                let mut texts = Vec::new();
                for arg in &args {
                    texts.push(self.value(arg)?.0);
                }
                Text::atom(format!("{name}({})", texts.join(", ")))
            }
            StdFn::Associated(name) => Text::atom(format!(
                "{}::{name}({})",
                self.cx.ty(e.ty)?,
                self.value(args[0])?.0
            )),
            StdFn::Support(r#trait, name) => {
                self.cx.uses.name(r#trait);
                let receiver = self.receiver(args[0])?;
                let rest = args[1..]
                    .iter()
                    .map(|a| Ok(self.value(a)?.0))
                    .collect::<R<Vec<_>>>()?;
                Text::atom(format!("{receiver}.{name}({})", rest.join(", ")))
            }
            StdFn::Unsafe(name) => {
                return self.unsupported(e, format!("raw memory operation {name}"));
            }
            StdFn::OrAbort => {
                if let Some(sure) = self.sure(args[0])? {
                    return Ok(sure);
                }
                Text::atom(format!(
                    "{}({})",
                    self.cx.uses.name("crate::runtime::or_abort"),
                    self.value(args[0])?.0
                ))
            }
            StdFn::Through | StdFn::Element => return self.unsupported(e, "a place of `std`"),
            StdFn::Truncate => {
                let value = self.freely(|c| c.value(args[0]))?.at(Binds::Cast);
                Text(format!("{value} as {}", self.cx.ty(e.ty)?), Binds::Cast)
            }
            StdFn::Unreachable => Text::atom("unreachable!()"),
            StdFn::Assert => {
                let name = if self.in_test {
                    "assert!".to_string()
                } else {
                    self.cx.uses.name("crate::runtime::assert")
                };
                Text::atom(format!("{name}({})", self.value(args[0])?.0))
            }
            StdFn::Abort => Text::atom(format!("{}()", self.cx.uses.name("crate::runtime::abort"))),
            StdFn::Inside => Text::atom(format!("{}.as_ref().unwrap()", self.receiver(args[0])?)),
        })
    }

    // Patterns.

    /// A pattern, or none where it matches only proofs. `through` says the
    /// matched value is a reference, which makes every binding one.
    fn pat(&mut self, p: &Pat, through: bool) -> R<Option<String>> {
        if self.ghost(p.ty) {
            return Ok(None);
        }
        Ok(Some(match &p.kind {
            PatKind::Wild => "_".into(),
            PatKind::Bind { local, mode, sub } => {
                let mode = match mode {
                    BindMode::ByRef => Some(Mode::Shr),
                    BindMode::ByRefMut => Some(Mode::Mut),
                    BindMode::ByValue => through.then_some(Mode::Shr),
                };
                self.refs[local.0 as usize] = mode;
                let mutable = if mode.is_none() && self.f.locals[local.0 as usize].mutable {
                    "mut "
                } else {
                    ""
                };
                let sub = match sub {
                    Some(sub) => format!(" @ {}", self.pat(sub, through)?.unwrap_or("_".into())),
                    None => String::new(),
                };
                format!("{mutable}{}{sub}", self.name(*local))
            }
            PatKind::Lit(lit) => literal(lit)?,
            PatKind::Range { lo, hi, inclusive } => {
                let end = |l: &Option<Lit>| {
                    l.as_ref()
                        .map(literal)
                        .transpose()
                        .map(Option::unwrap_or_default)
                };
                format!(
                    "{}{}{}",
                    end(lo)?,
                    if *inclusive { "..=" } else { ".." },
                    end(hi)?
                )
            }
            PatKind::Tuple(list) => tuple(&self.pats(list, through)?),
            PatKind::Struct { fields, rest } => {
                let Ty::Adt { path, .. } = self.cx.decl.ty(p.ty) else {
                    return Err("a pattern of this type".into());
                };
                let path = self.cx.path(*path).to_string();
                let name = self.cx.type_name(&path)?;
                let tuple = self
                    .cx
                    .world
                    .struct_decl(&path)
                    .is_some_and(|(_, s)| s.tuple);
                let (mut out, mut hidden) = (Vec::new(), *rest);
                for (field, pat) in fields {
                    let Some(pat) = self.pat(pat, through)? else {
                        continue;
                    };
                    let field = ident(field);
                    out.push(if tuple || pat == field {
                        pat
                    } else {
                        format!("{field}: {pat}")
                    });
                }
                hidden &= !out.iter().any(|f| f == "..");
                if hidden {
                    out.push("..".into());
                }
                if tuple {
                    format!("{name}({})", out.join(", "))
                } else {
                    format!("{name} {{ {} }}", out.join(", "))
                }
            }
            PatKind::Variant { variant, fields } => {
                let (name, names) = self.variant_name(p.ty, variant)?;
                let mut out = Vec::new();
                for (i, field) in fields.iter().enumerate() {
                    let Some(pat) = self.pat(field, through)? else {
                        continue;
                    };
                    out.push(match &names {
                        Some(names) if names[i] != pat => format!("{}: {pat}", names[i]),
                        _ => pat,
                    });
                }
                match (out.is_empty(), names) {
                    (true, _) => name,
                    (_, Some(_)) => format!("{name} {{ {} }}", out.join(", ")),
                    _ => format!("{name}({})", out.join(", ")),
                }
            }
            PatKind::Slice {
                prefix,
                rest,
                suffix,
            } => {
                let mut out = self.pats(prefix, through)?;
                if let Some(rest) = rest {
                    out.push(match &rest.kind {
                        PatKind::Wild => "..".into(),
                        _ => format!("{} @ ..", self.pat(rest, through)?.unwrap_or("_".into())),
                    });
                }
                out.extend(self.pats(suffix, through)?);
                format!("[{}]", out.join(", "))
            }
            PatKind::Or(list) => self.pats(list, through)?.join(" | "),
            PatKind::Deref(inner) => return self.pat(inner, through),
            PatKind::Proof { .. } => return Ok(None),
            PatKind::Any { .. } => return Err("a pattern of a trait value".into()),
        }))
    }

    fn pats(&mut self, list: &[Pat], through: bool) -> R<Vec<String>> {
        let mut out = Vec::new();
        for p in list {
            out.extend(self.pat(p, through)?);
        }
        Ok(out)
    }
}

pub fn literal(lit: &Lit) -> R<String> {
    Ok(match lit {
        Lit::Int(digits) => digits.clone(),
        Lit::Bool(b) => b.to_string(),
        Lit::Char(c) => format!("{:?}", char::from_u32(*c).ok_or("a character")?),
        Lit::Str(s) => format!("{s:?}"),
        Lit::Unit => "()".into(),
        Lit::Offset { .. } => return Err("a layout-dependent offset".into()),
        Lit::Float(_) => return Err("a float here".into()),
    })
}

fn unborrowed(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Borrow { place, .. } => place,
        _ => e,
    }
}

/// Without the block and the proofs around it.
fn unused(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Use { place, .. } => unused(place),
        ExprKind::Giving { value, .. } => unused(value),
        ExprKind::Block(b) if b.stmts.is_empty() && b.tail.is_some() => {
            unused(b.tail.as_ref().unwrap())
        }
        _ => e,
    }
}

fn returns(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Return(_) => true,
        ExprKind::Block(b) => match (b.stmts.last(), &b.tail) {
            (_, Some(t)) => returns(t),
            (Some(Stmt::Expr(e)), None) => returns(e),
            _ => false,
        },
        _ => false,
    }
}

fn infix(op: &str, a: Text, b: Text) -> Text {
    use Binds::*;
    let (binds, left, right) = match op {
        "||" => (Or, Or, And),
        "&&" => (And, And, Compare),
        "|" => (BitOr, BitOr, BitXor),
        "^" => (BitXor, BitXor, BitAnd),
        "&" => (BitAnd, BitAnd, Shift),
        "<<" | ">>" => (Shift, Shift, Sum),
        "+" | "-" => (Sum, Sum, Product),
        "*" | "/" | "%" => (Product, Product, Cast),
        _ => (Compare, BitOr, BitOr),
    };
    // `a as u32 < b` would open generic arguments
    let left = if op.starts_with('<') && a.1 == Cast {
        Prefix
    } else {
        left
    };
    // Rust has an order for `a ^ b >> 8`, and few readers know it
    let clear = |side: &Text, at: Binds| match op {
        "|" | "^" | "&"
            if matches!(side.1, Shift | Sum | Product | BitXor | BitAnd) && side.1 != binds =>
        {
            Cast
        }
        "<<" | ">>" if matches!(side.1, Sum | Product) => Cast,
        _ => at,
    };
    let (left, right) = (clear(&a, left), clear(&b, right));
    Text(format!("{} {op} {}", a.at(left), b.at(right)), binds)
}

/// The strongest reference a pattern binds.
fn binds_reference(p: &Pat) -> Mode {
    let all = |list: &mut dyn Iterator<Item = &Pat>| {
        list.map(binds_reference)
            .fold(Mode::Val, |a, b| match (a, b) {
                (Mode::Mut, _) | (_, Mode::Mut) => Mode::Mut,
                (Mode::Shr, _) | (_, Mode::Shr) => Mode::Shr,
                _ => Mode::Val,
            })
    };
    match &p.kind {
        PatKind::Bind {
            mode: BindMode::ByRef,
            ..
        } => Mode::Shr,
        PatKind::Bind {
            mode: BindMode::ByRefMut,
            ..
        } => Mode::Mut,
        PatKind::Bind { sub: Some(sub), .. } => binds_reference(sub),
        PatKind::Tuple(list) | PatKind::Or(list) | PatKind::Variant { fields: list, .. } => {
            all(&mut list.iter())
        }
        PatKind::Struct { fields, .. } => all(&mut fields.iter().map(|(_, p)| p)),
        PatKind::Slice {
            prefix,
            rest,
            suffix,
        } => all(&mut prefix.iter().chain(rest.as_deref()).chain(suffix)),
        PatKind::Deref(inner) => binds_reference(inner),
        _ => Mode::Val,
    }
}

fn mentions(d: &proverb_typed::TypedDecl, ty: TyId, param: &str) -> bool {
    match d.ty(ty) {
        Ty::Param(name) => name == param,
        Ty::Tuple(parts) | Ty::Dependent { parts, .. } | Ty::Adt { args: parts, .. } => {
            parts.iter().any(|&p| mentions(d, p, param))
        }
        Ty::Array { elem, len } => {
            matches!(len, proverb_typed::LenKey::Param(name) if name == param)
                || mentions(d, *elem, param)
        }
        Ty::Slice(elem) | Ty::Ptr(elem) => mentions(d, *elem, param),
        Ty::FnPtr { params, ret, .. } => {
            mentions(d, *ret, param) || params.iter().any(|&p| mentions(d, p, param))
        }
        _ => false,
    }
}
