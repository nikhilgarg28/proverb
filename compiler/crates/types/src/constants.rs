//! The values of constants and of the initial values of statics
//! (`const.expr`).
//!
//! A value is read from the initializer's syntax, once the initializer has
//! been checked against its type. It holds no types: the stage that places
//! it reads each part's type from the type it is used at.

use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::{Kind as K, Node, Span};

use crate::items::{ImplId, Reader, Sigs};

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
#[derive(Clone, Copy, Debug)]
pub(crate) enum NoValue {
    /// It is no constant expression (P0330): where, and what stands there.
    NotConstant(FileId, Span, &'static str),
    /// It is one that this compiler does not evaluate yet.
    Unsupported,
}

type R<T> = Result<T, NoValue>;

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
/// ([`crate::items::path_consts`]).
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
}

impl<'e, 'r> Eval<'e, 'r> {
    fn new(reader: &'e Reader<'r>, sigs: &'e Sigs) -> Self {
        Self {
            reader,
            sigs,
            owner: None,
            depth: 0,
            parts: 0,
        }
    }

    fn item(&mut self, id: ItemId) -> R<ConstValue> {
        let item = self.reader.item(id);
        self.declared(item.file, item.node, None)
    }

    fn associated(&mut self, imp: ImplId, k: usize) -> R<ConstValue> {
        let i = &self.sigs.impls[imp.0 as usize];
        self.declared(i.file, i.consts[k].node, Some(imp))
    }

    fn declared(&mut self, file: FileId, node: u32, owner: Option<ImplId>) -> R<ConstValue> {
        if self.depth == DEPTH {
            return Err(NoValue::Unsupported);
        }
        self.depth += 1;
        let outer = std::mem::replace(&mut self.owner, owner);
        let init = initializer(self.reader.node(file, node)).ok_or(NoValue::Unsupported)?;
        let value = self.expr(file, init);
        self.owner = outer;
        self.depth -= 1;
        value
    }

    fn all<'n>(
        &mut self,
        file: FileId,
        parts: impl Iterator<Item = Node<'n>>,
    ) -> R<Vec<ConstValue>> {
        parts
            .filter(|c| !c.is_token())
            .map(|c| self.expr(file, c))
            .collect()
    }

    fn expr(&mut self, file: FileId, e: Node<'_>) -> R<ConstValue> {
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
        match e.kind() {
            K::Lit => self.literal(file, e, false),
            K::PrefixExpr => {
                let operand = first()?;
                if e.child(K::Minus).is_some() && operand.kind() == K::Lit {
                    return self.literal(file, operand, true);
                }
                // an operator applied to a constant expression
                self.expr(file, operand)?;
                Err(NoValue::Unsupported)
            }
            K::ParenExpr => self.expr(file, first()?),
            K::TupleExpr => Ok(ConstValue::Tuple(self.all(file, e.children())?)),
            K::ArrayExpr => Ok(ConstValue::Array(self.all(file, e.children())?)),
            // the length was read with the type
            K::RepeatExpr => Ok(ConstValue::Repeat(Box::new(self.expr(file, first()?)?))),
            K::StructExpr => self.structure(file, e),
            K::PathExpr => self.path(file, e),
            K::CallExpr => self.construct(file, e),
            K::BinExpr | K::ChainExpr | K::CastExpr => {
                self.all(file, e.children().filter(|c| !crate::items::is_type_node(c.kind())))?;
                Err(NoValue::Unsupported)
            }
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

    fn literal(&mut self, file: FileId, lit: Node<'_>, negative: bool) -> R<ConstValue> {
        lit.children()
            .next()
            .and_then(|tok| scalar(tok, self.reader.text(file), negative))
            .ok_or(NoValue::Unsupported)
    }

    fn structure(&mut self, file: FileId, e: Node<'_>) -> R<ConstValue> {
        let text = self.reader.text(file);
        if e.children().any(|c| c.kind() == K::DotDot) {
            return Err(NoValue::Unsupported);
        }
        let mut fields = Vec::new();
        for init in e.children().filter(|c| c.kind() == K::FieldInit) {
            let name = init.child(K::Ident).ok_or(NoValue::Unsupported)?;
            let value = match init.children().filter(|c| !c.is_token()).last() {
                Some(v) => self.expr(file, v)?,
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
                let named =
                    crate::items::path_consts(self.reader, self.sigs, file, e, self.owner);
                // which of several is meant depends on the type
                match named.as_slice() {
                    [(imp, k)] => self.associated(*imp, *k),
                    _ => Err(NoValue::Unsupported),
                }
            }
            _ => self.named(file, tok, e.span()),
        }
    }

    /// A call: a variant or a tuple struct with its parts, or a call that
    /// runs.
    fn construct(&mut self, file: FileId, e: Node<'_>) -> R<ConstValue> {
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
        let parts = self.all(file, args.children())?;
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

/// The last name of a path.
fn last_name(path: Node<'_>) -> Option<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()?
        .children()
        .find(|c| matches!(c.kind(), K::Ident | K::SelfUpper))
}
