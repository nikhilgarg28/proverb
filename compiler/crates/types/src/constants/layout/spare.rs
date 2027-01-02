//! The spare values that the proof fields of a struct leave its numbers
//! (`layout.spare.read`), as the source has them: what a constant that measures
//! the struct needs.

use std::rc::Rc;

use num_bigint::BigInt;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, LocalKind};
use proverb_syntax::{Kind as K, Node};
use proverb_target::bounds::{BoundOp, place};
use proverb_target::layout::{Compare, Layout, conditioned};

use super::super::{
    ConstValue, Constant, Eval, Length, NoValue, R, Scope, Shape, Want, name_of, unparenthesized,
};
use crate::ty::IntTy;

/// A bound as it is written.
enum Bound<'r> {
    Number(i128),
    /// a constant of a module or of an implementation
    Item(ItemId),
    Associated(Constant<'r>),
    /// a const parameter of the struct, where it is named
    Param(Node<'r>),
    Negative(Box<Bound<'r>>),
    Op(BoundOp, Box<(Bound<'r>, Bound<'r>)>),
}

/// A struct whose proof fields are read.
struct Reading<'r> {
    file: FileId,
    scope: Scope<'r>,
    /// The name of each field, by where it is declared, and its type.
    fields: Vec<(u32, Node<'r>)>,
}

type Read<'r> = (usize, Compare, Bound<'r>);

impl<'r> Eval<'_, 'r> {
    /// The layouts `fields` of the fields of the struct `id`, each with the spare
    /// values that the proof fields leave it.
    pub(super) fn bounded(
        &mut self,
        id: ItemId,
        args: &Rc<[Want<'r>]>,
        fields: &mut [Layout],
    ) -> R<()> {
        let item = self.reader.item(id);
        let decl = self.reader.node(item.file, item.node);
        let Some(list) = decl.child(K::FieldList) else {
            return Ok(());
        };
        let declared = |field: Node<'r>| {
            let ty = field.children().find(|c| c.kind().is_type_node())?;
            Some((field.child(K::Ident)?.index(), ty))
        };
        let reading = Reading {
            file: item.file,
            scope: Scope {
                params: decl.child(K::Generics),
                args: args.clone(),
                ..Scope::default()
            },
            fields: (list.children())
                .filter(|c| c.kind() == K::Field)
                .filter_map(declared)
                .collect(),
        };
        let mut read = vec![];
        for &(_, ty) in &reading.fields {
            let ty = ty.unparenthesized_type();
            if ty.kind() == K::ProofType
                && let Some(p) = ty.children().find(|c| !c.is_token())
            {
                self.part(&reading, p, &mut read)?;
            }
        }
        let mut conditions = vec![vec![]; reading.fields.len()];
        for (field, compare, bound) in read {
            let (Some(int), value) = (self.number(&reading, field), self.bound(&reading, bound)?)
            else {
                continue;
            };
            let bytes = int.bits(self.cx.target) / 8;
            let seen = &mut conditions[field];
            // a comparison that is over the limit rules out nothing
            if let Some(n) = value {
                seen.push((compare, place(&n, bytes, int.signed())));
            }
        }
        for (i, conditions) in conditions.iter().enumerate() {
            if !conditions.is_empty()
                && let Some(int) = self.number(&reading, i)
                && let Some(layout) = fields.get_mut(i)
            {
                let bytes = int.bits(self.cx.target) / 8;
                layout.spare = conditioned(bytes, int.signed(), conditions);
            }
        }
        Ok(())
    }

    /// The type of the field at a position, if it is an integer type.
    fn number(&self, reading: &Reading<'r>, field: usize) -> Option<IntTy> {
        let (_, ty) = reading.fields[field];
        match self.shape(&Want::Written(reading.file, ty, reading.scope.clone())) {
            Shape::Int(int) => Some(int),
            _ => None,
        }
    }

    /// The comparisons that the proposition `e` lists.
    fn part(&self, reading: &Reading<'r>, e: Node<'r>, out: &mut Vec<Read<'r>>) -> R<()> {
        let e = unparenthesized(e);
        match e.kind() {
            K::BinExpr if self.operator(reading.file, e) == "&&" => {
                for side in e.children().filter(|c| !c.is_token()) {
                    self.part(reading, side, out)?;
                }
            }
            K::ChainExpr => {
                let text = self.reader.text(reading.file);
                let (mut left, mut op) = (None, String::new());
                for c in e.children() {
                    if c.is_token() {
                        op.push_str(c.text(text));
                    } else if let Some(l) = left.replace(c) {
                        out.extend(self.comparison(reading, l, &op, c)?);
                        op.clear();
                    }
                }
            }
            K::BinExpr => out.extend(self.sides(reading, e)?),
            K::PrefixExpr if e.child(K::Bang).is_some() => {
                let inner = e.children().find(|c| !c.is_token()).map(unparenthesized);
                if let Some(inner) = inner.filter(|e| e.kind() == K::BinExpr)
                    && let Some((field, compare, bound)) = self.sides(reading, inner)?
                {
                    out.push((field, compare.opposite(), bound));
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn sides(&self, reading: &Reading<'r>, e: Node<'r>) -> R<Option<Read<'r>>> {
        let op = self.operator(reading.file, e);
        let sides: Vec<_> = e.children().filter(|c| !c.is_token()).collect();
        match sides[..] {
            [l, r] => self.comparison(reading, l, &op, r),
            _ => Ok(None),
        }
    }

    fn comparison(
        &self,
        reading: &Reading<'r>,
        l: Node<'r>,
        op: &str,
        r: Node<'r>,
    ) -> R<Option<Read<'r>>> {
        let compare = match op {
            "<" => Compare::Lt,
            "<=" => Compare::Le,
            ">" => Compare::Gt,
            ">=" => Compare::Ge,
            "==" | "===" => Compare::Eq,
            "!=" | "!==" => Compare::Ne,
            _ => return Ok(None),
        };
        let (field, compare, bound) =
            match (self.named_field(reading, l), self.named_field(reading, r)) {
                (Some(field), None) => (field, compare, r),
                (None, Some(field)) => (field, compare.turned(), l),
                _ => return Ok(None),
            };
        let bound = self.written_bound(reading, field, bound)?;
        Ok(bound.map(|bound| (field, compare, bound)))
    }

    /// The field of an integer type that `e` names.
    fn named_field(&self, reading: &Reading<'r>, e: Node<'r>) -> Option<usize> {
        let e = unparenthesized(e);
        if e.kind() != K::PathExpr {
            return None;
        }
        let Def::Local(l) = self.reader.def(reading.file, name_of(e)?.index())? else {
            return None;
        };
        let field = reading
            .fields
            .iter()
            .position(|(name, _)| *name == l.decl)?;
        self.number(reading, field).map(|_| field)
    }

    /// The bound that `e` is for the field at the position `field`, if it is one.
    fn written_bound(
        &self,
        reading: &Reading<'r>,
        field: usize,
        e: Node<'r>,
    ) -> R<Option<Bound<'r>>> {
        let (file, e) = (reading.file, unparenthesized(e));
        let inner = || (e.children()).filter(|c| !c.is_token());
        Ok(match e.kind() {
            K::Lit => self.literal_number(file, e)?.map(Bound::Number),
            K::PrefixExpr if e.child(K::Minus).is_some() => {
                let Some(of) = inner().next() else {
                    return Ok(None);
                };
                (self.written_bound(reading, field, of)?).map(|b| Bound::Negative(Box::new(b)))
            }
            K::BinExpr => {
                let op = match self.operator(file, e).as_str() {
                    "+" => BoundOp::Add,
                    "-" => BoundOp::Sub,
                    "*" => BoundOp::Mul,
                    "/" => BoundOp::Div,
                    "%" => BoundOp::Rem,
                    "<<" => BoundOp::Shl,
                    _ => return Ok(None),
                };
                let sides: Vec<_> = inner().collect();
                let [l, r] = sides[..] else { return Ok(None) };
                let l = self.written_bound(reading, field, l)?;
                let r = self.written_bound(reading, field, r)?;
                l.zip(r).map(|sides| Bound::Op(op, Box::new(sides)))
            }
            K::PathExpr => self.named_bound(reading, e)?,
            K::CallExpr => self.zero(reading, field, e)?.then_some(Bound::Number(0)),
            _ => None,
        })
    }

    /// The number that a literal of an integer type is, or a byte character.
    fn literal_number(&self, file: FileId, e: Node<'r>) -> R<Option<i128>> {
        let Some(tok) = e.children().next() else {
            return Ok(None);
        };
        let text = tok.text(self.reader.text(file));
        match super::super::scalar(tok, self.reader.text(file), false) {
            Some(ConstValue::Int(n)) => Ok(Some(n)),
            // over 2^127, which this evaluator has no number for
            None if tok.kind() == K::Int => Err(NoValue::Unsupported),
            _ => {
                debug_assert!(!text.starts_with("b'"), "a byte character is a number");
                Ok(None)
            }
        }
    }

    fn named_bound(&self, reading: &Reading<'r>, e: Node<'r>) -> R<Option<Bound<'r>>> {
        let file = reading.file;
        let Some(name) = name_of(e) else {
            return Ok(None);
        };
        let def = self.reader.def(file, name.index());
        if let Some(Def::Local(l)) = def
            && l.kind == LocalKind::Generic
        {
            return Ok(Some(Bound::Param(e)));
        }
        // a parameter in the path makes it no bound
        let open = |at| {
            matches!(self.reader.def(file, at), Some(Def::SelfType))
                || matches!(self.reader.def(file, at), Some(Def::Local(_)))
        };
        if (e.index()..e.end_index()).any(open) {
            return Ok(None);
        }
        Ok(match def {
            Some(Def::Item(id)) if self.reader.item(id).kind == ItemKind::Const => {
                let item = self.reader.item(id);
                let ty = self.declared_ty(item.file, self.reader.node(item.file, item.node), None);
                matches!(self.shape(&ty), Shape::Int(_)).then_some(Bound::Item(id))
            }
            Some(Def::Member) => {
                let constant = self.cx.member(file, e).ok_or(NoValue::Unsupported)?;
                let owner = Some((constant.file, constant.owner.index()));
                let ty = self.declared_ty(constant.file, constant.decl, owner);
                matches!(self.shape(&ty), Shape::Int(_)).then_some(Bound::Associated(constant))
            }
            _ => None,
        })
    }

    /// Whether `e` is `T::zero_value()` of `std::num::Zeroable`, where `T` is the
    /// declared type of the field.
    fn zero(&self, reading: &Reading<'r>, field: usize, e: Node<'r>) -> R<bool> {
        let (file, text) = (reading.file, self.reader.text(reading.file));
        let parameter = |path: Node<'r>| {
            let of = path.children().find(|c| c.kind() == K::PathSeg)?;
            match self.reader.def(file, of.child(K::Ident)?.index())? {
                Def::Local(l) if l.kind == LocalKind::Generic => Some(l.decl),
                _ => None,
            }
        };
        let callee = e.children().find(|c| c.kind() == K::PathExpr);
        let Some(callee) =
            callee.filter(|c| name_of(*c).is_some_and(|n| n.text(text) == "zero_value"))
        else {
            return Ok(false);
        };
        let Some(of) = parameter(callee) else {
            return Ok(false);
        };
        let ty = reading.fields[field].1.unparenthesized_type();
        if ty.kind() != K::PathType || parameter(ty) != Some(of) {
            return Ok(false);
        }
        // the trait has to be seen where the parameter is declared
        let params = reading.scope.params.into_iter().flat_map(|p| p.children());
        let bounds = (params.filter(|p| p.child(K::Ident).is_some_and(|n| n.index() == of)))
            .flat_map(|p| p.index()..p.end_index());
        let zeroable = self.reader.std().lang_item("zeroable");
        let found = bounds.filter_map(|at| self.reader.def(file, at));
        match found
            .into_iter()
            .any(|def| matches!(def, Def::Item(id) if Some(id) == zeroable))
        {
            true => Ok(true),
            false => Err(NoValue::Unsupported),
        }
    }

    /// The value of a bound, None if it is over the limit. Each constant in it is
    /// needed (`const.eval.order`).
    fn bound(&mut self, reading: &Reading<'r>, bound: Bound<'r>) -> R<Option<BigInt>> {
        let value = match bound {
            Bound::Number(n) => return Ok(Some(n.into())),
            Bound::Negative(b) => return Ok(self.bound(reading, *b)?.map(|n| -n)),
            Bound::Op(op, sides) => {
                let (l, r) = *sides;
                let (l, r) = (self.bound(reading, l)?, self.bound(reading, r)?);
                return Ok(l.zip(r).and_then(|(l, r)| op.apply(l, r)));
            }
            Bound::Param(e) => {
                let len = Length::Written(reading.file, e, reading.scope.clone());
                return Ok(Some(self.length(len)?.into()));
            }
            Bound::Item(id) => self.beside(|eval| eval.item(id))?,
            Bound::Associated(constant) => self.beside(|eval| eval.associated(&constant))?,
        };
        match value {
            ConstValue::Int(n) => Ok(Some(n.into())),
            _ => Err(NoValue::Unsupported),
        }
    }

    /// `read`, where a type that is being laid out is not held inline.
    fn beside<T>(&mut self, read: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let inline = std::mem::replace(&mut self.inline, self.active.len());
        let value = read(self);
        self.inline = inline;
        value
    }
}
