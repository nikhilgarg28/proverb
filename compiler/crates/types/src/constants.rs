//! The values of constants and of the initial values of statics
//! (`const.expr`).
//!
//! A value is read from the initializer's syntax, once the initializer has
//! been checked against its type. It holds no types: the stage that places
//! it reads each part's type from the type it is used at.
//!
//! An operator needs the integer type it works in. That is the type an
//! operand is written with, or else the one expected of the expression.

use std::collections::HashMap;

use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

use crate::arithmetic::{self, Stop};
use crate::items::{ImplId, Reader, Sigs};
use crate::ty::{IntTy, Interner, Kind, List, Std, Ty, View};

/// The value of a constant expression.
#[derive(Clone, Debug)]
pub(crate) enum ConstValue {
    Int(i128),
    Char(char),
    Bool(bool),
    Tuple(Vec<ConstValue>),
    /// each written field, by name; a tuple struct's by position
    Struct(Vec<(String, ConstValue)>),
    /// a variant of an enum or union, by position
    Variant(u32, Vec<ConstValue>),
    Array(Vec<ConstValue>),
    /// `[v; n]`, whose length is in its type
    Repeat(Box<ConstValue>),
    /// a text, the value that a `Static<str>` leads to
    Text(String),
    /// A handle to a value placed in the compiled program
    /// (`types.static.form`), with the length of the array that a handle to
    /// a slice leads to.
    Placed(Box<ConstValue>, Option<u64>),
    /// a handle to a static, with the length of the array likewise
    Static(ItemId, Option<u64>),
}

impl ConstValue {
    /// The statics that the value leads to directly.
    pub(crate) fn statics(&self, into: &mut Vec<ItemId>) {
        match self {
            Self::Int(_) | Self::Char(_) | Self::Bool(_) | Self::Text(_) => {}
            Self::Tuple(parts) | Self::Variant(_, parts) | Self::Array(parts) => {
                parts.iter().for_each(|v| v.statics(into));
            }
            Self::Struct(fields) => fields.iter().for_each(|(_, v)| v.statics(into)),
            Self::Repeat(v) | Self::Placed(v, _) => v.statics(into),
            Self::Static(id, _) => into.push(*id),
        }
    }
}

/// Why an initializer has no value here.
#[derive(Clone, Debug)]
pub(crate) enum NoValue {
    /// It is no constant expression (P0330): where, and what stands there.
    NotConstant(FileId, Span, &'static str),
    /// An operator in it stops, as one past the range of its type
    /// (`const.eval`): the error to report.
    Stops(FileId, Box<Diagnostic>),
    /// It names a `static mut` where a handle is expected
    /// (`types.static.form`).
    NoHandle(FileId, Span),
    /// It is one that this compiler does not evaluate yet.
    Unsupported,
}

type R<T> = Result<T, NoValue>;

/// The type that is expected of an expression.
#[derive(Clone, Copy)]
enum Want {
    Type(Ty),
    Int(IntTy),
}

/// How many parts a value written out may have, counted at every use of a
/// constant within it.
const PARTS: u32 = 1 << 20;
/// How deep one constant may name another.
const DEPTH: u32 = 64;

/// The value of the constant `id`.
pub(crate) fn const_value(reader: &Reader<'_>, sigs: &Sigs, id: ItemId) -> R<ConstValue> {
    if reader.item(id).kind != ItemKind::Const {
        return Err(NoValue::Unsupported);
    }
    item_value(reader, sigs, id)
}

/// Constant arguments to a macro use the ordinary constant evaluator.
/// Admission walks both sides of a short circuit, even when one side
/// cannot affect this value. Record reads of named initializers through
/// Reader so that the caller's replay key includes them.
pub(crate) fn macro_scalar_source<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
) -> bool {
    macro_constant_source(reader, sigs, file, arg, false)
}

// Attributes also admit data constructors. Inspect all operands before
// evaluation so an unevaluated branch cannot hide a call or a layout read.
// The evaluator still short-circuits when computing the actual value.
pub(crate) fn macro_constant_source<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
    aggregate: bool,
) -> bool {
    if arg.kind() == K::Lit {
        return true;
    }
    let mut pending = vec![(file, arg, None)];
    let mut seen = std::collections::HashSet::new();
    let eval = Eval::new(reader, sigs);
    while let Some((file, e, owner)) = pending.pop() {
        match e.kind() {
            K::Lit => continue,
            K::ParenExpr | K::TupleExpr => {}
            K::PrefixExpr if e.child(K::Bang).is_some() || e.child(K::Minus).is_some() => {}
            K::BinExpr
                if matches!(
                    eval.operator(file, e).as_str(),
                    "&&" | "||"
                        | "&"
                        | "|"
                        | "^"
                        | "+"
                        | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "<<"
                        | ">>"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                ) => {}
            K::ArrayExpr | K::RepeatExpr | K::CastExpr | K::ChainExpr if aggregate => {}
            K::StructExpr if aggregate => {
                pending.extend(
                    e.children()
                        .filter(|n| n.kind() == K::FieldInit)
                        .map(|n| (file, n, owner)),
                );
                continue;
            }
            K::FieldInit if aggregate && e.children().any(|n| !n.is_token()) => {}
            K::CallExpr if aggregate => {
                let Some(callee) = e.child(K::PathExpr) else {
                    return false;
                };
                match last_name(callee).and_then(|n| reader.def(file, n.index())) {
                    Some(Def::Variant(..)) => {}
                    Some(Def::Item(id)) if sigs.adts.get(&id).is_some_and(|a| a.tuple) => {}
                    _ => return false,
                }
                let Some(args) = e.child(K::Args) else {
                    return false;
                };
                pending.extend(
                    args.children()
                        .filter(|n| !n.is_token())
                        .map(|n| (file, n, owner)),
                );
                continue;
            }
            K::PathExpr | K::FieldInit => {
                let Some(def) = constant_path(reader, file, e) else {
                    return false;
                };
                if matches!(def, Def::Item(id) | Def::Variant(id, _) if reader.module_output(id)) {
                    return false;
                }
                if aggregate && matches!(def, Def::Variant(..)) {
                    continue;
                }
                let Some((source, node, scope)) =
                    initializer_site(reader, sigs, file, e, owner, def)
                else {
                    return false;
                };
                if !aggregate && scope.is_some() {
                    return false;
                }
                if seen.insert((source, node)) {
                    let Some(init) = initializer(reader.node(source, node)) else {
                        return false;
                    };
                    pending.push((source, init, scope));
                }
                continue;
            }
            _ => return false,
        }
        pending.extend(
            e.children()
                .filter(|n| crate::check::is_expr(n.kind()))
                .map(|n| (file, n, owner)),
        );
    }
    true
}

// Shorthand fields name the constant directly on the identifier.
// Resolve the same dependencies for admission and diagnostic tracing.
fn constant_path(reader: &Reader<'_>, file: FileId, e: Node<'_>) -> Option<Def> {
    let name = match e.kind() {
        K::PathExpr => last_name(e)?,
        K::FieldInit if e.children().all(|n| n.is_token()) => e.child(K::Ident)?,
        _ => return None,
    };
    reader.def(file, name.index())
}

fn initializer_site(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    e: Node<'_>,
    owner: Option<ImplId>,
    def: Def,
) -> Option<(FileId, u32, Option<ImplId>)> {
    match def {
        Def::Member => {
            let (imp, k) = crate::items::path_const(reader, sigs, file, e, owner)?;
            let i = &sigs.impls[imp.0 as usize];
            Some((i.file, i.consts[k].node, Some(imp)))
        }
        Def::Item(id) => {
            let item = reader.item(id);
            (item.kind == ItemKind::Const).then_some((item.file, item.node, None))
        }
        _ => None,
    }
}

/// Explain a rejected macro input in terms of the forbidden dependency it
/// depends on. Only follow resolved constant reads and direct calls. This
/// walk never grants permission to run a call in a constant expression.
pub(crate) fn argument_restriction<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
) -> Option<String> {
    let std = reader.std();
    let queries = [
        (std.lang_item("mem.size_of"), "size_of"),
        (std.lang_item("mem.align_of"), "align_of"),
        (std.lang_item("layout.size"), "layout_size"),
        (std.lang_item("layout.align"), "layout_align"),
    ];
    let mut pending = vec![(file, arg, None)];
    let mut seen = std::collections::HashSet::new();
    while let Some((file, node, owner)) = pending.pop() {
        if matches!(node.kind(), K::FnItem | K::MacroItem | K::TemplateExpr) {
            continue;
        }
        pending.extend(
            node.children()
                .filter(|n| !n.is_token())
                .map(|n| (file, n, owner)),
        );
        let Some(def) = constant_path(reader, file, node) else {
            continue;
        };
        if let Def::Item(id) | Def::Variant(id, _) = def
            && reader.module_output(id)
        {
            return Some(format!(
                "cannot name generated declaration `{}`",
                reader.item(id).name
            ));
        }
        if let Some((source, index, scope)) = initializer_site(reader, sigs, file, node, owner, def)
        {
            if seen.insert((source, index))
                && let Some(body) = initializer(reader.node(source, index))
            {
                pending.push((source, body, scope));
            }
            continue;
        }
        let Def::Item(id) = def else { continue };
        if !node.parent().is_some_and(|p| p.kind() == K::CallExpr) {
            continue;
        }
        let item = reader.item(id);
        if item.kind != ItemKind::Fn || !seen.insert((item.file, item.node)) {
            continue;
        }
        if let Some((_, name)) = queries.iter().find(|(q, _)| *q == Some(id)) {
            return Some(format!("does not use {name}"));
        }
        if let Some(body) = reader.node(item.file, item.node).child(K::Block) {
            pending.push((item.file, body, None));
        }
    }
    None
}

/// The inferred type is local to the struct header. Rebuild a closed
/// attribute's type from its resolved declaration so the constant evaluator
/// sees the field types, including Static targets and integer widths.
pub(crate) fn attribute_value<'r>(
    reader: &Reader<'r>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'r>,
    declaration: ItemId,
) -> R<ConstValue> {
    if !macro_constant_source(reader, sigs, file, arg, true) {
        return Err(NoValue::NotConstant(
            file,
            arg.span(),
            "a nonconstant attribute",
        ));
    }
    let mut types = crate::ty::Types::new(&sigs.interner);
    let expected = sigs
        .adts
        .get(&declaration)
        .filter(|a| a.generics.is_empty() && a.indices.is_empty())
        .map(|_| {
            let empty = types.mk_list(&[]);
            Want::Type(types.mk(Kind::Adt(declaration, empty)))
        });
    let mut eval = Eval::new(reader, sigs);
    eval.types = types.view();
    eval.expr(file, arg, expected)
}

pub(crate) fn macro_scalar(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    arg: Node<'_>,
    ty: Ty,
) -> R<ConstValue> {
    Eval::new(reader, sigs).expr(file, arg, Some(Want::Type(ty)))
}

/// The value the constant or static `id` is declared with.
pub(crate) fn item_value(reader: &Reader<'_>, sigs: &Sigs, id: ItemId) -> R<ConstValue> {
    Eval::new(reader, sigs).item(id)
}

/// The value of an implementation's associated constant, `usize::MAX`
/// ([`crate::items::path_const`]).
pub(crate) fn associated_value(
    reader: &Reader<'_>,
    sigs: &Sigs,
    imp: ImplId,
    k: usize,
) -> R<ConstValue> {
    Eval::new(reader, sigs).associated(imp, k)
}

/// The handle that `e` forms where a `Static<target>` is expected
/// (`types.static.form`). `target` names no parameter, and is a type of the
/// body that `local` belongs to. None if `e` is of the type `Static<target>`
/// itself.
pub(crate) fn handle(
    reader: &Reader<'_>,
    sigs: &Sigs,
    local: &Interner,
    owner: Option<ImplId>,
    (file, e): (FileId, Node<'_>),
    target: Ty,
) -> R<Option<ConstValue>> {
    let mut eval = Eval::new(reader, sigs);
    eval.types.local = local;
    eval.owner = owner;
    eval.formed(file, e, target)
}

/// The error where a `static mut` is named and a handle is expected.
pub(crate) fn no_handle(at: Span) -> Diagnostic {
    Diagnostic::new(
        crate::codes::MISMATCH,
        "a `static mut` has no handle",
        at,
        "a `Static` is expected here",
    )
    .note("a `Static` leads to a value that never changes, and a `static mut` is written while the program runs")
}

/// The expression a declaration is initialized with.
pub(crate) fn initializer(decl: Node<'_>) -> Option<Node<'_>> {
    decl.children()
        .skip_while(|c| c.kind() != K::Eq)
        .find(|c| !c.is_token())
}

/// The value of a literal's token.
pub(crate) fn scalar(tok: Node<'_>, text: &str, negative: bool) -> Option<ConstValue> {
    let written = tok.text(text);
    match tok.kind() {
        K::Int => {
            let (v, _) = crate::check::int_value(written)?;
            let v = i128::try_from(v).ok()?;
            Some(ConstValue::Int(if negative { -v } else { v }))
        }
        K::Char if !negative => proverb_syntax::lex::char_value(written).map(|c| {
            if written.starts_with('b') {
                ConstValue::Int(c as i128)
            } else {
                ConstValue::Char(c)
            }
        }),
        K::True if !negative => Some(ConstValue::Bool(true)),
        K::False if !negative => Some(ConstValue::Bool(false)),
        _ => None,
    }
}

struct Eval<'e, 'r> {
    reader: &'e Reader<'r>,
    sigs: &'e Sigs,
    /// the declarations' types, and those of the body an expression is in
    types: View<'e>,
    /// the implementation the constant being read is declared in
    owner: Option<ImplId>,
    depth: u32,
    parts: u32,
    /// The numbers, truth values and characters of the constants read so
    /// far: one that is named twice is not worked out twice.
    known: HashMap<ItemId, ConstValue>,
}

impl<'e, 'r> Eval<'e, 'r> {
    fn new(reader: &'e Reader<'r>, sigs: &'e Sigs) -> Self {
        Self {
            reader,
            sigs,
            types: View {
                global: &sigs.interner,
                local: &sigs.interner,
            },
            owner: None,
            depth: 0,
            parts: 0,
            known: HashMap::new(),
        }
    }

    fn item(&mut self, id: ItemId) -> R<ConstValue> {
        if let Some(value) = self.known.get(&id) {
            return Ok(value.clone());
        }
        let item = self.reader.item(id);
        let ty = self.sigs.declared(self.reader, id);
        let value = self.declared(item.file, item.node, ty, None)?;
        if let ConstValue::Int(_) | ConstValue::Bool(_) | ConstValue::Char(_) = value {
            self.known.insert(id, value.clone());
        }
        Ok(value)
    }

    fn associated(&mut self, imp: ImplId, k: usize) -> R<ConstValue> {
        let i = &self.sigs.impls[imp.0 as usize];
        self.declared(i.file, i.consts[k].node, Some(i.consts[k].ty), Some(imp))
    }

    fn declared(
        &mut self,
        file: FileId,
        node: u32,
        ty: Option<Ty>,
        owner: Option<ImplId>,
    ) -> R<ConstValue> {
        if self.depth == DEPTH {
            return Err(NoValue::Unsupported);
        }
        self.depth += 1;
        let outer = std::mem::replace(&mut self.owner, owner);
        let init = initializer(self.reader.node(file, node)).ok_or(NoValue::Unsupported)?;
        let value = self.expr(file, init, ty.map(Want::Type));
        self.owner = outer;
        self.depth -= 1;
        value
    }

    /// The values of `parts`, each of the type `ty` gives for its position.
    fn all<'n>(
        &mut self,
        file: FileId,
        parts: impl Iterator<Item = Node<'n>>,
        ty: impl Fn(usize) -> Option<Ty>,
    ) -> R<Vec<ConstValue>> {
        parts
            .filter(|c| !c.is_token())
            .enumerate()
            .map(|(i, c)| self.expr(file, c, ty(i).map(Want::Type)))
            .collect()
    }

    fn expr(&mut self, file: FileId, e: Node<'_>, want: Option<Want>) -> R<ConstValue> {
        self.parts += 1;
        if self.parts > PARTS {
            return Err(NoValue::Unsupported);
        }
        let first = || {
            e.children()
                .find(|c| !c.is_token())
                .ok_or(NoValue::Unsupported)
        };
        let not = |what| Err(NoValue::NotConstant(file, e.span(), what));
        let ty = match want {
            Some(Want::Type(ty)) => Some(ty),
            _ => None,
        };
        let kind = ty.map(|ty| self.types.kind(ty));
        if let Some(Kind::Std(Std::Static, target)) = kind
            && let Some(handle) = self.formed(file, e, at(&self.types, target, 0).unwrap())?
        {
            return Ok(handle);
        }
        let element = match kind {
            Some(Kind::Array(elem, _)) => Some(elem),
            _ => None,
        };
        match e.kind() {
            K::Lit if matches!(kind, Some(Kind::Str | Kind::Slice(_))) => {
                self.text(file, e).ok_or(NoValue::Unsupported)
            }
            K::Lit => self.literal(file, e, false),
            K::PrefixExpr => self.prefix(file, e, first()?, want),
            K::ParenExpr => self.expr(file, first()?, want),
            K::TupleExpr => {
                let types = self.types;
                Ok(ConstValue::Tuple(self.all(
                    file,
                    e.children(),
                    |i| match kind {
                        Some(Kind::Tuple(l)) => at(&types, l, i),
                        _ => None,
                    },
                )?))
            }
            K::ArrayExpr => Ok(ConstValue::Array(
                self.all(file, e.children(), |_| element)?,
            )),
            // the length was read with the type
            K::RepeatExpr => Ok(ConstValue::Repeat(Box::new(self.expr(
                file,
                first()?,
                element.map(Want::Type),
            )?))),
            K::StructExpr => self.structure(file, e, ty),
            K::PathExpr => self.path(file, e),
            K::CallExpr => self.construct(file, e, ty),
            K::BinExpr => self.binary(file, e, want),
            K::ChainExpr => self.chain(file, e),
            K::CastExpr => self.cast(file, e, first()?),
            K::MethodCall => not("a method call"),
            K::IfExpr | K::MatchExpr | K::WhileExpr | K::LoopExpr | K::ForExpr => {
                not("control flow")
            }
            K::Block => not("a block"),
            K::ClosureExpr => not("a closure"),
            K::RefExpr => not("a borrow"),
            K::TryExpr | K::TryBlockExpr => not("control flow"),
            _ => Err(NoValue::Unsupported),
        }
    }

    fn int_ty(&self, want: Option<Want>) -> Option<IntTy> {
        match want? {
            Want::Int(i) => Some(i),
            Want::Type(ty) => match self.types.kind(ty) {
                Kind::Int(i) => Some(i),
                _ => None,
            },
        }
    }

    /// The integer type that `e` is written with: a suffix's, a constant's
    /// or a conversion's.
    fn written_ty(&self, file: FileId, e: Node<'_>) -> Option<IntTy> {
        let mut parts = e.children().filter(|c| !c.is_token());
        match e.kind() {
            K::Lit => {
                let written = e.child(K::Int)?.text(self.reader.text(file));
                match crate::check::int_value(written)?.1? {
                    crate::check::Suffix::Int(i) => Some(i),
                    crate::check::Suffix::Float(_) => None,
                }
            }
            K::ParenExpr | K::PrefixExpr => self.written_ty(file, parts.next()?),
            K::PathExpr => match self.reader.def(file, last_name(e)?.index())? {
                Def::Member => {
                    let (imp, k) =
                        crate::items::path_const(self.reader, self.sigs, file, e, self.owner)?;
                    self.int_ty(Some(Want::Type(
                        self.sigs.impls[imp.0 as usize].consts[k].ty,
                    )))
                }
                Def::Item(id) => self.int_ty(self.sigs.declared(self.reader, id).map(Want::Type)),
                _ => None,
            },
            K::BinExpr => {
                let (l, r) = (parts.next()?, parts.next()?);
                match self.operator(file, e).as_str() {
                    // the count's type says nothing of the result's
                    "<<" | ">>" => self.written_ty(file, l),
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => self
                        .written_ty(file, l)
                        .or_else(|| self.written_ty(file, r)),
                    _ => None,
                }
            }
            K::CastExpr => {
                let to = e
                    .children()
                    .find(|c| crate::items::is_type_node(c.kind()))?;
                let def = self.reader.def(file, last_name(to)?.index());
                IntTy::from_name(crate::items::std_name(def)?.0)
            }
            _ => None,
        }
    }

    /// An operator's tokens: `<<` is two.
    fn operator(&self, file: FileId, e: Node<'_>) -> String {
        let text = self.reader.text(file);
        e.children()
            .filter(|c| c.is_token())
            .map(|c| c.text(text))
            .collect()
    }

    /// What `result`, computed in the type `ty` for `e`, gives.
    fn settled(
        &self,
        file: FileId,
        e: Node<'_>,
        ty: IntTy,
        result: Result<i128, Stop>,
    ) -> R<ConstValue> {
        match result {
            Ok(v) => Ok(ConstValue::Int(v)),
            Err(Stop::Unheld) => Err(NoValue::Unsupported),
            Err(why) => {
                let written = e.text(self.reader.text(file));
                let d = arithmetic::no_value(written, e.span(), ty, self.sigs.target, why);
                Err(NoValue::Stops(file, Box::new(d)))
            }
        }
    }

    fn prefix(
        &mut self,
        file: FileId,
        e: Node<'_>,
        operand: Node<'_>,
        want: Option<Want>,
    ) -> R<ConstValue> {
        let minus = e.child(K::Minus).is_some();
        if minus && operand.kind() == K::Lit {
            return self.literal(file, operand, true);
        }
        let value = self.expr(file, operand, want)?;
        let int = self.written_ty(file, operand).or(self.int_ty(want));
        match (value, int) {
            (ConstValue::Bool(b), _) if e.child(K::Bang).is_some() => Ok(ConstValue::Bool(!b)),
            (ConstValue::Int(v), Some(int)) if minus => {
                let v = arithmetic::negate(int, self.sigs.target, v);
                self.settled(file, e, int, v)
            }
            (ConstValue::Int(v), Some(int)) if e.child(K::Bang).is_some() => {
                let v = arithmetic::complement(int, self.sigs.target, v);
                self.settled(file, e, int, v)
            }
            _ => Err(NoValue::Unsupported),
        }
    }

    fn binary(&mut self, file: FileId, e: Node<'_>, want: Option<Want>) -> R<ConstValue> {
        let parts: Vec<_> = e.children().filter(|c| !c.is_token()).collect();
        // a proof written with the operator (`by`) is a third part
        let &[l, r] = parts.as_slice() else {
            return Err(NoValue::Unsupported);
        };
        let op = self.operator(file, e);
        match op.as_str() {
            // the right side counts only where the program would run it
            "&&" | "||" => {
                let ConstValue::Bool(left) = self.expr(file, l, None)? else {
                    return Err(NoValue::Unsupported);
                };
                return if left == (op == "&&") {
                    self.expr(file, r, None)
                } else {
                    Ok(ConstValue::Bool(left))
                };
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                return self.compare(file, l, &op, r).map(ConstValue::Bool);
            }
            _ => {}
        }
        let shift = matches!(op.as_str(), "<<" | ">>");
        let int = self.written_ty(file, e).or(self.int_ty(want));
        let a = self.operand(file, l, int)?;
        let b = self.operand(file, r, if shift { Some(IntTy::U32) } else { int })?;
        match (a, b, int) {
            (ConstValue::Bool(a), ConstValue::Bool(b), _) => match op.as_str() {
                "&" => Ok(ConstValue::Bool(a & b)),
                "|" => Ok(ConstValue::Bool(a | b)),
                "^" => Ok(ConstValue::Bool(a ^ b)),
                _ => Err(NoValue::Unsupported),
            },
            (ConstValue::Int(a), ConstValue::Int(b), Some(int)) => {
                let v = arithmetic::binary(&op, int, self.sigs.target, a, b)
                    .ok_or(NoValue::Unsupported)?;
                self.settled(file, e, int, v)
            }
            (ConstValue::Struct(_) | ConstValue::Variant(..), _, _) => Err(NoValue::NotConstant(
                file,
                e.span(),
                "an operator that a type defines",
            )),
            _ => Err(NoValue::Unsupported),
        }
    }

    /// The value of an operand in the integer type `int`, unless it is
    /// written with another.
    fn operand(&mut self, file: FileId, e: Node<'_>, int: Option<IntTy>) -> R<ConstValue> {
        self.expr(file, e, int.map(Want::Int))
    }

    fn compare(&mut self, file: FileId, l: Node<'_>, op: &str, r: Node<'_>) -> R<bool> {
        let int = self
            .written_ty(file, l)
            .or_else(|| self.written_ty(file, r));
        let a = self.operand(file, l, int)?;
        let b = self.operand(file, r, int)?;
        let order = match (a, b) {
            (ConstValue::Int(a), ConstValue::Int(b)) => a.cmp(&b),
            (ConstValue::Bool(a), ConstValue::Bool(b)) => a.cmp(&b),
            (ConstValue::Char(a), ConstValue::Char(b)) => a.cmp(&b),
            _ => return Err(NoValue::Unsupported),
        };
        Ok(match op {
            "==" => order.is_eq(),
            "!=" => order.is_ne(),
            "<" => order.is_lt(),
            "<=" => order.is_le(),
            ">" => order.is_gt(),
            ">=" => order.is_ge(),
            _ => return Err(NoValue::Unsupported),
        })
    }

    /// `a <= b < c`: each neighbors' comparison, up to the first that fails.
    fn chain(&mut self, file: FileId, e: Node<'_>) -> R<ConstValue> {
        let text = self.reader.text(file);
        let mut left = None;
        let mut op = String::new();
        for c in e.children() {
            if c.is_token() {
                op.push_str(c.text(text));
                continue;
            }
            if let Some(l) = left.replace(c)
                && !self.compare(file, l, &std::mem::take(&mut op), c)?
            {
                return Ok(ConstValue::Bool(false));
            }
        }
        Ok(ConstValue::Bool(true))
    }

    /// `x as T` (`ops.int.convert`): the same number in the type `T`.
    fn cast(&mut self, file: FileId, e: Node<'_>, from: Node<'_>) -> R<ConstValue> {
        let to = self.written_ty(file, e).ok_or(NoValue::Unsupported)?;
        let v = match self.operand(file, from, Some(to))? {
            ConstValue::Int(v) => v,
            ConstValue::Char(c) => i128::from(u32::from(c)),
            _ => return Err(NoValue::Unsupported),
        };
        let v = arithmetic::fit(to, self.sigs.target, Some(v));
        self.settled(file, e, to, v)
    }

    fn literal(&mut self, file: FileId, lit: Node<'_>, negative: bool) -> R<ConstValue> {
        lit.children()
            .next()
            .and_then(|tok| scalar(tok, self.reader.text(file), negative))
            .ok_or(NoValue::Unsupported)
    }

    /// The type of a part of the declared type `ty`, whose own declaration
    /// says `part`.
    fn part_ty(
        &self,
        ty: Option<Ty>,
        part: impl Fn(&crate::items::AdtSig) -> Option<Ty>,
    ) -> Option<Ty> {
        let Kind::Adt(id, args) = self.types.kind(ty?) else {
            return None;
        };
        let part = part(self.sigs.adts.get(&id)?)?;
        match self.types.kind(part) {
            Kind::Param(i) => at(&self.types, args, i as usize),
            _ => Some(part),
        }
    }

    fn structure(&mut self, file: FileId, e: Node<'_>, ty: Option<Ty>) -> R<ConstValue> {
        let text = self.reader.text(file);
        if e.children().any(|c| c.kind() == K::DotDot) {
            return Err(NoValue::Unsupported);
        }
        let mut fields = Vec::new();
        for init in e.children().filter(|c| c.kind() == K::FieldInit) {
            let name = init.child(K::Ident).ok_or(NoValue::Unsupported)?;
            let value = match init.children().filter(|c| !c.is_token()).last() {
                Some(v) => {
                    let written = name.text(text);
                    let ty = self.part_ty(ty, |adt| {
                        adt.fields.iter().find(|f| f.name == written).map(|f| f.ty)
                    });
                    self.expr(file, v, ty.map(Want::Type))?
                }
                // `P { x }` names the constant `x`
                None => self.named(file, name, name.span())?,
            };
            fields.push((name.text(text).to_string(), value));
        }
        Ok(ConstValue::Struct(fields))
    }

    /// The value the name at `tok` has.
    fn named(&mut self, file: FileId, tok: Node<'_>, at: Span) -> R<ConstValue> {
        match self.reader.def(file, tok.index()) {
            Some(Def::Item(id)) => match self.reader.item(id).kind {
                ItemKind::Const => self.item(id),
                ItemKind::Static => Err(NoValue::NotConstant(file, at, "the name of a static")),
                _ => Err(NoValue::Unsupported),
            },
            Some(Def::Variant(_, i)) => Ok(ConstValue::Variant(i, Vec::new())),
            Some(Def::Local(_)) => Err(NoValue::NotConstant(
                file,
                at,
                "the name of a variable or a parameter",
            )),
            _ => Err(NoValue::Unsupported),
        }
    }

    /// The type that the constant or static named by the path `e` is
    /// declared with, and the static.
    fn declaration(&self, file: FileId, e: Node<'_>) -> Option<(Ty, Option<ItemId>)> {
        match self.reader.def(file, last_name(e)?.index())? {
            Def::Member => {
                let (imp, k) =
                    crate::items::path_const(self.reader, self.sigs, file, e, self.owner)?;
                Some((self.sigs.impls[imp.0 as usize].consts[k].ty, None))
            }
            Def::Item(id) => {
                let of = (self.reader.item(id).kind == ItemKind::Static).then_some(id);
                Some((self.sigs.declared(self.reader, id)?, of))
            }
            _ => None,
        }
    }

    /// The handle that `e` forms where a `Static<target>` is expected
    /// (`types.static.form`), or None if `e` is one itself.
    fn formed(&mut self, file: FileId, e: Node<'_>, target: Ty) -> R<Option<ConstValue>> {
        let mut bare = e;
        while bare.kind() == K::ParenExpr {
            bare = (bare.children().find(|c| !c.is_token())).ok_or(NoValue::Unsupported)?;
        }
        let elem = match self.types.kind(target) {
            Kind::Slice(elem) => Some(elem),
            _ => None,
        };
        let mut len = None;
        if bare.kind() == K::PathExpr
            && let Some((ty, of)) = self.declaration(file, bare)
        {
            if self.handles(ty) > self.handles(target) {
                return Ok(None);
            }
            if elem.is_some()
                && let Kind::Array(_, n) = self.types.kind(ty)
                && let Kind::Numeral(n) = self.types.kind(n)
            {
                len = Some(n);
            }
            if let Some(id) = of {
                let item = self.reader.item(id);
                if self
                    .reader
                    .node(item.file, item.node)
                    .child(K::Mut)
                    .is_some()
                {
                    return Err(NoValue::NoHandle(file, e.span()));
                }
                return Ok(Some(ConstValue::Static(id, len)));
            }
        }
        let value = match elem {
            Some(elem) => self.elements(file, bare, elem, &mut len)?,
            None => self.expr(file, bare, Some(Want::Type(target)))?,
        };
        Ok(Some(ConstValue::Placed(Box::new(value), len)))
    }

    /// The value of an array constant expression whose elements are of the
    /// type `elem`, and its length.
    fn elements(
        &mut self,
        file: FileId,
        e: Node<'_>,
        elem: Ty,
        len: &mut Option<u64>,
    ) -> R<ConstValue> {
        let value = match e.kind() {
            K::Lit => self.text(file, e).ok_or(NoValue::Unsupported)?,
            K::ArrayExpr => ConstValue::Array(self.all(file, e.children(), |_| Some(elem))?),
            K::RepeatExpr => {
                let mut parts = e.children().filter(|c| !c.is_token());
                let (Some(value), Some(count)) = (parts.next(), parts.next()) else {
                    return Err(NoValue::Unsupported);
                };
                match self.expr(file, count, Some(Want::Int(IntTy::Usize)))? {
                    ConstValue::Int(n) => *len = u64::try_from(n).ok(),
                    _ => return Err(NoValue::Unsupported),
                }
                let value = self.expr(file, value, Some(Want::Type(elem)))?;
                ConstValue::Repeat(Box::new(value))
            }
            _ => self.expr(file, e, None)?,
        };
        if let ConstValue::Array(parts) = &value {
            *len = Some(parts.len() as u64);
        }
        Ok(value)
    }

    /// How many `Static`s the type `ty` starts with.
    fn handles(&self, mut ty: Ty) -> u32 {
        let mut n = 0;
        while let Kind::Std(Std::Static, l) = self.types.kind(ty)
            && let Some(target) = at(&self.types, l, 0)
        {
            (ty, n) = (target, n + 1);
        }
        n
    }

    /// The value of a text or byte literal.
    fn text(&self, file: FileId, lit: Node<'_>) -> Option<ConstValue> {
        let written = lit.child(K::Str)?.text(self.reader.text(file));
        Some(if written.starts_with('b') {
            let bytes = proverb_syntax::lex::byte_string_value(written)?;
            ConstValue::Array(bytes.iter().map(|b| ConstValue::Int((*b).into())).collect())
        } else {
            ConstValue::Text(proverb_syntax::lex::string_value(written)?)
        })
    }

    fn path(&mut self, file: FileId, e: Node<'_>) -> R<ConstValue> {
        let tok = last_name(e).ok_or(NoValue::Unsupported)?;
        match self.reader.def(file, tok.index()) {
            Some(Def::Member) => {
                let (imp, k) =
                    crate::items::path_const(self.reader, self.sigs, file, e, self.owner)
                        .ok_or(NoValue::Unsupported)?;
                self.associated(imp, k)
            }
            _ => self.named(file, tok, e.span()),
        }
    }

    /// A call: a variant or a tuple struct with its parts, or a call that
    /// runs.
    fn construct(&mut self, file: FileId, e: Node<'_>, ty: Option<Ty>) -> R<ConstValue> {
        let runs = Err(NoValue::NotConstant(file, e.span(), "a call"));
        let Some(callee) = e.children().find(|c| c.kind() == K::PathExpr) else {
            return runs;
        };
        let tok = last_name(callee).ok_or(NoValue::Unsupported)?;
        let def = self.reader.def(file, tok.index());
        let tuple_struct = match def {
            Some(Def::Variant(..)) => false,
            Some(Def::Item(id)) if self.sigs.adts.get(&id).is_some_and(|a| a.tuple) => true,
            _ => return runs,
        };
        let args = e.child(K::Args).ok_or(NoValue::Unsupported)?;
        let count = args.children().filter(|c| !c.is_token()).count();
        let types: Vec<_> = (0..count)
            .map(|i| {
                self.part_ty(ty, |adt| match def {
                    Some(Def::Variant(_, v)) => {
                        adt.variants.get(v as usize)?.payload.get(i).copied()
                    }
                    _ => adt.fields.get(i).map(|f| f.ty),
                })
            })
            .collect();
        let parts = self.all(file, args.children(), |i| types[i])?;
        Ok(match def {
            Some(Def::Variant(_, i)) if !tuple_struct => ConstValue::Variant(i, parts),
            _ => ConstValue::Struct(
                parts
                    .into_iter()
                    .enumerate()
                    .map(|(i, v)| (i.to_string(), v))
                    .collect(),
            ),
        })
    }
}

/// The type at position `i` of `l`, if it has that many.
fn at(types: &View<'_>, l: List, i: usize) -> Option<Ty> {
    types.list(l).get(i).copied()
}

/// The last name of a path.
fn last_name(path: Node<'_>) -> Option<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()?
        .children()
        .find(|c| matches!(c.kind(), K::Ident | K::SelfUpper))
}
