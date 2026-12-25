//! Asm code (`asm.code`, `asm.instr`, RFC 0121): what may stand between
//! `asm A [..] new [..]` and
//! `end asm [..]`, and that an instruction is called nowhere
//! else. A port of `asmFault` of `lean/Proverb/CoreSpec/Asm.lean`.
//!
//! What instructions need and give are their signatures, and a register is an
//! ordinary local, so everything else about a block is the checker's usual
//! work.

use super::check::{Chk, CoreError, Rule};
use super::kernel::Kernel;
use super::{Arg, FnResult, FnSig, Operand, Place, RVal, Register, Stmt, Target, Ty};
use proverb_store::terms::Store;

/// The first statement of a body that may not stand where it does.
pub fn asm_code(k: &Kernel<'_>, st: &mut Store, body: &Stmt) -> Chk<()> {
    Walk {
        k,
        st,
        declared: vec![],
    }
    .stmt(None, body)
}

/// What an instruction's declaration may be (`asm.instr`): a signature with
/// nothing but its operands and its contract.
pub(super) fn instruction_sig(sig: &FnSig, body: bool) -> Chk<()> {
    let plain = !body
        && sig.intrinsic.is_none()
        && !sig.erased
        && !sig.c_abi
        && !sig.drop_def
        && matches!(&sig.ret, FnResult::Owned { ty } if *ty == Ty::unit());
    if sig.instruction.is_some() && !plain {
        return Err(CoreError::new(
            Rule::AsmInstr,
            "an instruction has no body, no other marking and no result",
        ));
    }
    Ok(())
}

/// The block around a statement: its architecture, and its registers in the
/// two lists that its start gives.
#[derive(Clone, Copy)]
struct Block<'s> {
    arch: &'s str,
    inputs: &'s [String],
    new: &'s [String],
}

impl<'s> Block<'s> {
    fn registers(&self) -> impl Iterator<Item = &'s String> {
        self.inputs.iter().chain(self.new)
    }

    fn contains(&self, x: &String) -> bool {
        self.registers().any(|y| y == x)
    }

    /// An operand of an instruction names a register of the block, whole, or
    /// reads what it holds, or is a constant (`asm.operand`): none of these
    /// runs anything.
    fn operand(&self, a: &Arg) -> bool {
        let register = |x: &String| self.contains(x);
        match a {
            Arg::Mut {
                p: Place::Loc { x },
            }
            | Arg::Shr {
                p: Place::Loc { x },
            } => register(x),
            Arg::Val {
                o: Operand::Copy { p },
            } => p.register_root().is_some_and(register),
            Arg::Val {
                o: Operand::Const { .. },
            } => true,
            _ => false,
        }
    }
}

impl Place {
    /// The local a place is, or is a part of. A static, an element and a
    /// range are none.
    pub fn register_root(&self) -> Option<&String> {
        match self {
            Place::Loc { x } => Some(x),
            Place::Field { p, .. } | Place::Payload { p, .. } => p.register_root(),
            _ => None,
        }
    }
}

fn fault(rule: Rule, detail: impl Into<String>) -> Chk<()> {
    Err(CoreError::new(rule, detail.into()).here())
}

struct Walk<'w, 'k, 's> {
    k: &'w Kernel<'k>,
    st: &'w mut Store,
    /// The locals declared so far, the newest last. `None` is a local that
    /// has ended, whose name may be declared again.
    declared: Vec<(&'s str, Option<&'s Ty>)>,
}

impl<'s> Walk<'_, '_, 's> {
    /// The register that the local `x` is.
    fn register(&mut self, x: &str) -> Option<&Register> {
        let (_, ty) = self.declared.iter().rev().find(|(y, _)| *y == x)?;
        self.k.register(self.st, (*ty)?)
    }

    fn is_flag(&mut self, x: &str) -> bool {
        self.register(x).is_some_and(|r| r.flag)
    }

    /// `asm arch [xs..] new [ys..]`: each is a register of the architecture,
    /// no two are one register (`asm.reg`), and no input is a flag.
    fn start(&mut self, b: Block<'s>) -> Chk<()> {
        let mut names = vec![];
        for x in b.registers() {
            match self.register(x) {
                Some(r) if r.arch == b.arch => names.push(r.name.clone()),
                _ => {
                    return fault(
                        Rule::AsmReg,
                        format!("a block lists a local that is not a register of {}", b.arch),
                    );
                }
            }
        }
        names.sort_unstable();
        if names.windows(2).any(|w| w[0] == w[1]) {
            return fault(Rule::AsmReg, "a block lists one register twice");
        }
        if b.inputs.iter().any(|x| self.is_flag(x)) {
            return fault(Rule::AsmInput, "a flag is an input of a block");
        }
        Ok(())
    }

    /// `end asm [gone..]`, which keeps no flag.
    fn finish(&mut self, block: Option<Block<'s>>, gone: &[String]) -> Chk<()> {
        let Some(b) = block else {
            return fault(Rule::AsmBlock, "the end of asm code outside it");
        };
        if !gone.iter().all(|x| b.contains(x)) {
            return fault(
                Rule::AsmBlock,
                "a block ends a local that is not one of its registers",
            );
        }
        if b.registers().any(|x| !gone.contains(x) && self.is_flag(x)) {
            return fault(Rule::AsmBlock, "a flag leaves a block");
        }
        Ok(())
    }

    fn call(&mut self, block: Option<Block<'s>>, f: &Target, args: &[Arg]) -> Chk<()> {
        // a function that is not declared is an error of the call's own check
        match (self.k.instruction(&f.callee), block) {
            (None, None) => Ok(()),
            (None, Some(_)) => match self.k.sig(self.st, &f.callee, &f.evidence) {
                Some(sig) if !sig.erased => {
                    fault(Rule::AsmCode, "a call of an ordinary function in asm code")
                }
                _ => Ok(()),
            },
            (Some(_), None) => fault(Rule::AsmInstr, "an instruction is called outside asm code"),
            (Some(i), Some(b)) if i.arch != b.arch => fault(
                Rule::AsmInstr,
                format!("an instruction of {} in asm code for {}", i.arch, b.arch),
            ),
            (Some(_), Some(b)) if !args.iter().all(|a| b.operand(a)) => fault(
                Rule::AsmOperand,
                "an operand is neither a register of the block, what one holds, nor a constant",
            ),
            (Some(_), Some(_)) => Ok(()),
        }
    }

    fn stmt(&mut self, mut block: Option<Block<'s>>, mut s: &'s Stmt) -> Chk<()> {
        let outer = self.declared.len();
        loop {
            // what may not stand in asm code, and the rule that says so
            let refused = match s {
                Stmt::Asm { .. } => Some((Rule::AsmCode, "asm code in asm code")),
                Stmt::Assign { r, .. } if !matches!(r, RVal::Term { .. } | RVal::Call { .. }) => {
                    Some((Rule::AsmCode, "a value is computed in asm code"))
                }
                Stmt::Release { .. } => Some((Rule::AsmCode, "a borrow is released in asm code")),
                Stmt::SelectVal { .. } => Some((Rule::AsmCode, "a value is moved in asm code")),
                Stmt::HoldCall { .. } => Some((Rule::AsmCode, "an accessor is called in asm code")),
                Stmt::Enter { .. } => Some((Rule::AsmCode, "a scope is entered in asm code")),
                Stmt::OpenAny { .. } => {
                    Some((Rule::AsmCode, "a trait value is opened in asm code"))
                }
                Stmt::Case { .. } | Stmt::CasePlace { .. } => {
                    Some((Rule::AsmCode, "a branch in asm code"))
                }
                Stmt::Join { .. } => Some((Rule::AsmCode, "a join point in asm code")),
                Stmt::Loop { .. } => Some((Rule::AsmCode, "a loop in asm code")),
                Stmt::Jump { .. }
                | Stmt::Continue { .. }
                | Stmt::Break { .. }
                | Stmt::Ret { .. }
                | Stmt::RetPlaces { .. } => {
                    Some((Rule::AsmBlock, "control leaves asm code before its end"))
                }
                // calls of instructions, and what runs nothing
                Stmt::Assign { .. }
                | Stmt::EndAsm { .. }
                | Stmt::Var { .. }
                | Stmt::EndE { .. }
                | Stmt::LetE { .. }
                | Stmt::Bind { .. }
                | Stmt::Unpack { .. }
                | Stmt::Destruct { .. }
                | Stmt::Pack { .. }
                | Stmt::Select { .. }
                | Stmt::Clear { .. }
                | Stmt::Hold { .. }
                | Stmt::Absurd { .. } => None,
            };
            if let (Some((rule, detail)), Some(_)) = (refused, block) {
                return fault(rule, detail);
            }
            s = match s {
                Stmt::Asm {
                    arch,
                    inputs,
                    new,
                    rest,
                } => {
                    let b = Block { arch, inputs, new };
                    self.start(b)?;
                    block = Some(b);
                    rest
                }
                Stmt::EndAsm { gone, rest } => {
                    self.finish(block, gone)?;
                    block = None;
                    rest
                }
                Stmt::Var { x, ty, rest } => {
                    self.declared.push((x, Some(ty)));
                    rest
                }
                Stmt::EndE { x, rest } => {
                    if block.is_some_and(|b| b.contains(x)) {
                        return fault(Rule::AsmReg, "a register of a block ends in it");
                    }
                    self.declared.push((x, None));
                    rest
                }
                Stmt::Assign { r, rest, .. } => {
                    if let RVal::Call { f, args, .. } = r {
                        self.call(block, f, args)?;
                    }
                    rest
                }
                Stmt::HoldCall { f, args, rest, .. } => {
                    self.call(block, f, args)?;
                    rest
                }
                Stmt::LetE { rest, .. }
                | Stmt::Bind { rest, .. }
                | Stmt::Unpack { rest, .. }
                | Stmt::Destruct { rest, .. }
                | Stmt::Pack { rest, .. }
                | Stmt::Select { rest, .. }
                | Stmt::SelectVal { rest, .. }
                | Stmt::Clear { rest, .. }
                | Stmt::Hold { rest, .. }
                | Stmt::Release { rest, .. }
                | Stmt::Enter { rest, .. }
                | Stmt::OpenAny { body: rest, .. } => rest,
                Stmt::Case { arms, .. } => {
                    for (_, (_, body)) in arms {
                        self.stmt(block, body)?;
                    }
                    break;
                }
                Stmt::CasePlace { arms, .. } => {
                    for (_, body) in arms {
                        self.stmt(block, body)?;
                    }
                    break;
                }
                Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                    self.stmt(block, body)?;
                    rest
                }
                Stmt::Jump { .. }
                | Stmt::Continue { .. }
                | Stmt::Break { .. }
                | Stmt::Ret { .. }
                | Stmt::RetPlaces { .. }
                // no run reaches it
                | Stmt::Absurd { .. } => break,
            };
        }
        self.declared.truncate(outer);
        Ok(())
    }
}
