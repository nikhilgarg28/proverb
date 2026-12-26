//! Memory behind an address (`asm.mem.address`, `asm.mem.right`) in the
//! typed tree.

use super::{Emit, R, unsupported};
use crate::check::asm_memory::{Operand, pointed};
use crate::items::Mode;
use crate::ty::{IntTy, Kind};
use proverb_syntax::Node;
use proverb_typed as t;

impl<'a> Emit<'a> {
    /// `rdi = p.ptr()` (`asm.input`): checking gives the call no type of its
    /// own.
    pub(super) fn pointer_input(&mut self, e: Node<'a>) -> R<Option<t::Expr>> {
        let Some(place) = pointed(e, self.text) else {
            return Ok(None);
        };
        if self.body.exprs.contains_key(&e.index()) {
            return Ok(None);
        }
        let place = Box::new(self.expr(place)?);
        let ty = self.intern(t::Ty::Int(t::IntTy::U64));
        Ok(Some(self.node_expr(e, ty, t::ExprKind::Address { place })))
    }

    /// The address that the input `a` is.
    pub(super) fn address(&mut self, a: Node<'a>) -> R<Option<t::Address>> {
        match Operand::address(a, self.text) {
            Some(operand) => self.address_of(a, &operand),
            None => Ok(None),
        }
    }

    /// The address of an operand, if its base is a register.
    fn address_of(&mut self, a: Node<'a>, operand: &Operand<'a>) -> R<Option<t::Address>> {
        let Some(holds) = self.held_ty(operand.base) else {
            return Ok(None);
        };
        if self.view.kind(holds) != Kind::Int(IntTy::U64) {
            return unsupported(a, "an address in a register of this kind");
        }
        let base = self.held(operand.base, operand.base, holds)?;
        let index = match operand.index(self.text) {
            Some((register, scale)) => Some((self.held(register, register, holds)?, scale)),
            None => None,
        };
        let Some(offset) = operand.offset(self.text) else {
            return unsupported(a, "an address with a constant of another form");
        };
        Ok(Some(t::Address {
            base,
            index,
            offset,
        }))
    }

    /// `a.mem(&p)` as an argument of an instruction.
    pub(super) fn memory_operand(&mut self, a: Node<'a>, m: Mode) -> R<Option<t::Expr>> {
        if self.logic {
            return Ok(None);
        }
        let Some(operand) = Operand::of(a, self.text) else {
            return Ok(None);
        };
        let Some(address) = self.address_of(a, &operand)? else {
            return Ok(None);
        };
        let Some((place, _)) = operand.place() else {
            return unsupported(a, "a memory operand that lends nothing");
        };
        let outside = std::mem::replace(&mut self.term_index, true);
        let place = self.expr(place);
        self.term_index = outside;
        let place = Box::new(place?);
        let ty = place.ty;
        let lent = match m {
            Mode::Val => t::ExprKind::Use {
                mode: t::UseMode::Copy,
                place,
            },
            Mode::Shr | Mode::Mut => t::ExprKind::Borrow {
                mode: super::mode(m),
                place,
            },
        };
        let memory = t::Memory {
            address,
            operand: self.node_expr(a, ty, lent),
        };
        let kind = t::ExprKind::Memory(Box::new(memory));
        Ok(Some(self.node_expr(a, ty, kind)))
    }

    /// `xs[i]` where the index is a term.
    pub(super) fn term_element(
        &mut self,
        n: Node<'a>,
        base: Node<'a>,
        index: Node<'a>,
    ) -> R<t::ExprKind> {
        let base = self.expr(base)?;
        if !matches!(
            self.tys[base.ty.0 as usize],
            t::Ty::Array { .. } | t::Ty::Slice(_)
        ) {
            return unsupported(n, "an index of a value that is not an array or slice");
        }
        let was = std::mem::replace(&mut self.logic, true);
        let index = self.term(index);
        self.logic = was;
        Ok(t::ExprKind::Index {
            base: Box::new(base),
            index: Box::new(index?),
            via: None,
            proof: None,
        })
    }
}
