//! `asm` blocks (`asm.block`). The block's registers are locals from just
//! before it: the inputs are set there, by ordinary code, and those that its
//! value reads live until the value is made.

use super::{Body, Dest, Frame, R, payload_place, unsupported};
use proverb_core::chapter13 as c;
use proverb_typed as t;

/// The variant of a register that holds something (`asm.reg`).
const SET: &str = "Set";

/// The operands of an instruction: registers of its block, what they hold, and
/// constants (`asm.operand`). It reads its inputs before it writes, so one
/// may be in a register that it changes (`asm.operand.order`).
pub(super) fn operands<E: std::borrow::Borrow<t::Expr>>(
    registers: &[String],
    es: &[E],
    args: &[c::Arg],
) -> R<()> {
    for (e, a) in es.iter().zip(args) {
        let p = match a {
            c::Arg::Val {
                o: c::Operand::Const { .. },
            } => continue,
            c::Arg::Mut { p }
            | c::Arg::Shr { p }
            | c::Arg::Val {
                o: c::Operand::Copy { p },
            } => p.register_root(),
            _ => None,
        };
        if !p.is_some_and(|x| registers.contains(x)) {
            return unsupported(
                e.borrow().node,
                "an instruction on anything but registers and constants",
            );
        }
    }
    Ok(())
}

impl Body<'_> {
    pub(super) fn asm(&mut self, asm: &t::Asm, dest: Dest) -> R<()> {
        let depth = self.seg.flow.scope.len();
        let mut inputs = vec![];
        for (register, set) in &asm.inputs {
            let x = self.declare_register(set.node, *register)?;
            let place = c::Place::Loc { x: x.clone() };
            self.expr_into(set, Dest::Place(place, set.node))?;
            if self.ended() {
                return Ok(());
            }
            inputs.push(x);
        }
        let mut new = vec![];
        for register in &asm.new {
            new.push(self.declare_register(asm.body.node, *register)?);
        }
        let kept: Vec<String> = asm.kept.iter().map(|r| self.local(*r)).collect();
        let gone: Vec<String> = (inputs.iter().chain(&new))
            .filter(|x| !kept.contains(x))
            .cloned()
            .collect();
        // each holds something, if nothing that is known (`asm.reg`)
        self.seg.flow.whole.extend(new.iter().cloned());
        self.asm_registers = Some(inputs.iter().chain(&new).cloned().collect());
        self.push(Frame::Asm {
            arch: asm.arch.clone(),
            inputs,
            new,
        });
        let facts = self.scoped_facts.len();
        self.level += 1;
        let level = self.level;
        let done = self.asm_body(&asm.body, gone, dest);
        self.level -= 1;
        done?;
        // The code is one line of instructions, so what is known at its end
        // is known after it (`asm.block.facts`).
        for (_, known) in &mut self.scoped_facts[facts..] {
            *known = self.level;
        }
        self.leave_scope(level)?;
        self.alias_holds.retain(|(l, _)| *l < level);
        if !self.ended() {
            self.end_to(depth)?;
        }
        Ok(())
    }

    /// The instructions, the end of the asm code, and its value.
    fn asm_body(&mut self, body: &t::Block, gone: Vec<String>, dest: Dest) -> R<()> {
        let value = self.statements(body, false);
        self.asm_registers = None;
        let value = value?;
        self.end_asm(gone);
        let held = self.holds.len();
        match value.as_deref() {
            Some(value) => self.expr_into(value, dest)?,
            None => self.unit_into(dest),
        }
        self.released(held)
    }

    /// Declare the local of a register, which holds nothing yet.
    fn declare_register(&mut self, node: t::NodeId, register: t::LocalId) -> R<String> {
        let ty = self.body_ty(node, self.f_local_ty(register))?;
        let x = self.local(register);
        self.declare(x.clone(), ty);
        Ok(x)
    }

    /// The end of the asm code, where the registers in `gone` end too.
    fn end_asm(&mut self, gone: Vec<String>) {
        if self.ended() {
            return;
        }
        let flow = &mut self.seg.flow;
        flow.scope.retain(|x| !gone.contains(x));
        for x in &gone {
            flow.whole.remove(x);
        }
        self.push(Frame::EndAsm { gone });
    }

    /// The place of what a register holds: search proves that it is `Set`
    /// (`asm.reg.read`).
    pub(super) fn held(&mut self, e: &t::Expr, register: &t::Expr) -> R<c::Place> {
        let p = self.place(register)?;
        if !matches!(p, c::Place::Loc { .. }) {
            return unsupported(e.node, "reading a register that is not a local");
        }
        self.registers.insert(self.next_id, register.node);
        let proof = self.hole();
        let h = self.fresh("h");
        let at = std::mem::replace(&mut self.at, e.node);
        self.push(Frame::Select {
            p: p.clone(),
            v: SET.to_owned(),
            proof,
            h,
        });
        self.at = at;
        Ok(payload_place(&p, SET, 0))
    }
}
