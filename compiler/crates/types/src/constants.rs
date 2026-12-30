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
use crate::ty::{IntTy, Interner, Kind, List, Store, Ty};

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
}

/// Why an initializer has no value here.
#[derive(Clone, Debug)]
pub(crate) enum NoValue {
    /// It is no constant expression (P0330): where, and what stands there.
    NotConstant(FileId, Span, &'static str),
    /// An operator in it stops, as one past the range of its type
    /// (`const.eval`): the error to report.
    Stops(FileId, Box<Diagnostic>),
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
    /// the implementation the constant being read is declared in
    owner: Option<ImplId>,
    depth: u32,
    parts: u32,
    /// The numbers, truth values and characters of the constants read so
    /// far: one that is named twice is not worked out twice.
    known: HashMap<ItemId, ConstValue>,
    /// The types of the handles in the shared static that is read, each with
    /// the type of what is written for it (`static.shared`).
    starts: Vec<(Ty, Ty)>,
}

impl<'e, 'r> Eval<'e, 'r> {
    fn new(reader: &'e Reader<'r>, sigs: &'e Sigs) -> Self {
        Self {
            reader,
            sigs,
            owner: None,
            depth: 0,
            parts: 0,
            known: HashMap::new(),
            starts: Vec::new(),
        }
    }

    fn item(&mut self, id: ItemId) -> R<ConstValue> {
        if let Some(value) = self.known.get(&id) {
            return Ok(value.clone());
        }
        let item = self.reader.item(id);
        let ty = self.sigs.declared(self.reader, id);
        let mut starts = Vec::new();
        if let Some(shared) = self.sigs.shared(self.reader, id) {
            shared.starts(&mut starts);
        }
        let outer = std::mem::replace(&mut self.starts, starts);
        let value = self.declared(item.file, item.node, ty, None);
        self.starts = outer;
        let value = value?;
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
        let start = |ty| self.starts.iter().find(|(h, _)| *h == ty).map(|(_, t)| *t);
        let want = match want {
            Some(Want::Type(ty)) => Some(Want::Type(start(ty).unwrap_or(ty))),
            want => want,
        };
        let ty = match want {
            Some(Want::Type(ty)) => Some(ty),
            _ => None,
        };
        let kind = ty.map(|ty| self.sigs.interner.kind(ty));
        let element = match kind {
            Some(Kind::Array(elem, _)) => Some(elem),
            _ => None,
        };
        match e.kind() {
            K::Lit => self.literal(file, e, false),
            K::PrefixExpr => self.prefix(file, e, first()?, want),
            K::ParenExpr => self.expr(file, first()?, want),
            K::TupleExpr => {
                let sigs = self.sigs;
                Ok(ConstValue::Tuple(self.all(
                    file,
                    e.children(),
                    |i| match kind {
                        Some(Kind::Tuple(l)) => at(&sigs.interner, l, i),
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
            Want::Type(ty) => match self.sigs.interner.kind(ty) {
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
        let Kind::Adt(id, args) = self.sigs.interner.kind(ty?) else {
            return None;
        };
        let part = part(self.sigs.adts.get(&id)?)?;
        match self.sigs.interner.kind(part) {
            Kind::Param(i) => at(&self.sigs.interner, args, i as usize),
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
            _ => Err(NoValue::Unsupported),
        }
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
fn at(types: &Interner, l: List, i: usize) -> Option<Ty> {
    (i < types.len(l)).then(|| types.at(l, i))
}

/// The last name of a path.
fn last_name(path: Node<'_>) -> Option<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()?
        .children()
        .find(|c| matches!(c.kind(), K::Ident | K::SelfUpper))
}
