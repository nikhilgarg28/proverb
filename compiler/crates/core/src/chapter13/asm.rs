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
use super::terms::{Terms, View, bound_below, name_occurrences};
use super::{
    Arg, FnResult, FnSig, Instruction, LogicalTy, MemAddr, Mode, Operand, OperandForm, Place, RVal,
    Register, Stmt, Target, Tm, Ty,
};
use proverb_store::terms::Store;

/// The first statement of a body that may not stand where it does.
pub fn asm_code(k: &Kernel<'_>, st: &mut Store, body: &Stmt) -> Chk<()> {
    Walk {
        k,
        st,
        declared: vec![],
        points: vec![],
        holds: vec![],
    }
    .stmt(At::default(), body)
}

/// What an instruction's declaration may be (`asm.instr`): a signature with
/// nothing but its operands, its contract and whether it jumps.
pub(super) fn instruction_sig(sig: &FnSig, body: bool) -> Chk<()> {
    let Some(i) = &sig.instruction else {
        return Ok(());
    };
    let result = |ty: &Ty| match i.jump {
        None => *ty == Ty::unit(),
        Some(_) => matches!(ty, Ty::Bool | Ty::Never),
    };
    let plain = !body
        && sig.intrinsic.is_none()
        && !sig.erased
        && !sig.c_abi
        && !sig.drop_def
        && matches!(&sig.ret, FnResult::Owned { ty } if result(ty));
    if !plain {
        return Err(CoreError::new(
            Rule::AsmInstr,
            "an instruction has no body, no other marking, and no result but whether it jumps",
        ));
    }
    Ok(())
}

/// The entries `form x` of a signature (`core.asm.form`): only an instruction
/// has them, one for each operand at most, of the type of forms and for an
/// operand in a register or in memory.
pub(super) fn forms_sig(k: &Kernel<'_>, st: &mut Store, sig: &FnSig) -> Chk<()> {
    let fault = |detail: String| Err(CoreError::new(Rule::AsmForm, detail));
    let entries: Vec<_> = (sig.needs.iter())
        .filter_map(|q| Some((q.form.as_ref()?, &q.ty)))
        .collect();
    for (n, (x, ty)) in entries.iter().enumerate() {
        if sig.instruction.is_none() {
            return fault("the form of an operand for a function that is no instruction".into());
        }
        if entries[..n].iter().any(|(y, _)| y == x) {
            return fault("two entries for the form of one operand".into());
        }
        if k.form(st, ty, OperandForm::Register(0)).is_none() {
            return fault(format!("the form of {x} is of another type"));
        }
        let Some((_, (m, t))) = sig.params.iter().find(|p| &p.0 == *x) else {
            return fault(format!("no operand {x}"));
        };
        let operand = match m {
            Mode::Val => true,
            Mode::Mut if k.in_register(st, t) => true,
            _ => k.memory(st, t).is_some(),
        };
        if !operand {
            return fault(format!("{x} is no operand in a register or in memory"));
        }
    }
    Ok(())
}

/// Whether an instruction asks for the address of its operand `x`
/// (`core.asm.form.home`): whether something in its contract reads the form
/// of `x` as more than a register, a place or a constant. This goes by how the
/// contract is written, so it can say yes where a conversion would show that
/// the address does not matter. A port of `asksForAddress` of
/// `lean/Proverb/CoreSpec/Erase.lean`.
pub fn asks_for_address(st: &Store, sig: &FnSig, x: &str) -> bool {
    let types = || {
        let needs = sig.needs.iter().map(|q| &q.ty);
        needs.chain(sig.gives.iter().map(|g| &g.1))
    };
    sig.needs.iter().any(|q| {
        let (Some(y), LogicalTy::Ty { r#type: forms }) = (&q.form, &q.ty) else {
            return false;
        };
        let View::Const { name, .. } = st.tm_view(*forms) else {
            return false;
        };
        let recursor = format!("{}.rec", st.name(name));
        let read = |ty: &LogicalTy| {
            let LogicalTy::Ty { r#type } = ty else {
                return false;
            };
            let mut names = vec![];
            name_occurrences(st, *r#type, &mut names);
            let all = names.iter().filter(|n| **n == q.name).count();
            all != forms_not_read(st, &recursor, &q.name, *r#type)
        };
        y == x && types().any(read)
    })
}

/// How often `q` is only taken apart by a `match`, a use of `recursor`, whose
/// arm for `Memory` leaves out the address.
fn forms_not_read(st: &Store, recursor: &str, q: &str, t: Tm) -> usize {
    let go = |t| forms_not_read(st, recursor, q, t);
    let lam = |t| match st.tm_view(t) {
        View::Lam { body, .. } => Some(body),
        _ => None,
    };
    match st.tm_view(t) {
        View::App { f, args } => {
            let items = st.args_items(args);
            // `rec R register memory constant`, applied to `q`
            let taken = || {
                let View::Const { name, .. } = st.tm_view(f) else {
                    return false;
                };
                st.name(name) == recursor
                    && items.len() >= 5
                    && matches!(st.tm_view(items[4]), View::Var { x } if st.name(x) == q)
                    && lam(items[2]).is_some_and(|body| !bound_below(st, body, 1, 0))
            };
            go(f) + items.iter().map(|&a| go(a)).sum::<usize>() + usize::from(taken())
        }
        View::Lam { domain, body } | View::Pi { domain, body } => go(domain) + go(body),
        View::LetE { ty, value, body } => go(ty) + go(value) + go(body),
        _ => 0,
    }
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
    /// reads what it holds, or is a constant, or a place in memory that is no
    /// register (`asm.operand`): none of these runs anything.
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
            Arg::Mem { p, .. } => p.frame_root().is_some_and(|x| !register(x)),
            Arg::MemAt {
                at: MemAddr { sum, .. },
                ..
            }
            | Arg::Addr { sum } => sum.registers().all(
                |o| matches!(o, Operand::Copy { p } if p.register_root().is_some_and(register)),
            ),
            Arg::Part { p, .. } => p.register_root().is_some_and(register),
            _ => false,
        }
    }
}

impl Arg {
    /// An operand in memory (`core.asm.mem`), at an address or not.
    pub fn in_memory(&self) -> bool {
        matches!(self, Arg::Mem { .. } | Arg::MemAt { .. })
    }

    /// The rule that keeps the argument for instructions: a place in memory,
    /// a part of a register or an address is one of no other function.
    pub fn instruction_only(&self) -> Option<Rule> {
        match self {
            Arg::Mem { .. } | Arg::MemAt { .. } => Some(Rule::AsmMem),
            Arg::Part { .. } => Some(Rule::AsmPart),
            Arg::Addr { .. } => Some(Rule::AsmAddr),
            _ => None,
        }
    }
}

impl Place {
    /// The place is found at run time: no index in it is a term.
    pub fn located(&self) -> bool {
        match self {
            Place::Loc { .. } | Place::Stat { .. } => true,
            Place::ElemAt { .. } => false,
            Place::Field { p, .. }
            | Place::Payload { p, .. }
            | Place::AnyPayload { p }
            | Place::Elem { p, .. }
            | Place::Fixed { p, .. }
            | Place::Range { p, .. } => p.located(),
        }
    }

    /// The local whose memory a place is in, or is a part of, at an offset
    /// that is known when the program is compiled (`core.asm.mem`).
    pub fn frame_root(&self) -> Option<&String> {
        match self {
            Place::Loc { x } => Some(x),
            Place::Field { p, .. } => p.frame_root(),
            Place::Elem { p, index, .. } if matches!(**index, Operand::Const { .. }) => {
                p.frame_root()
            }
            _ => None,
        }
    }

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

/// Where the walk is.
#[derive(Clone, Copy, Default)]
struct At<'s> {
    block: Option<Block<'s>>,
    /// On the way into a label, where only what runs nothing may stand.
    taken: bool,
    /// How many of `Walk::points` and `Walk::holds` are not of the block. A
    /// label among the first of these is one of a block that has ended.
    points: usize,
    holds: usize,
}

/// What a name that a jump goes to is.
#[derive(Clone, Copy, PartialEq)]
enum Point {
    Label,
    /// A join point or a loop.
    Join,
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
    /// The points that a jump can go to, the newest last.
    points: Vec<(&'s str, Point)>,
    /// The holds, the newest last. `false` is one that has been released.
    holds: Vec<(&'s str, bool)>,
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

    /// A jump to `j` (`asm.label`): in a block to its labels alone, and after
    /// a block to none of them.
    fn jump(&self, at: At<'s>, j: &str) -> Chk<()> {
        let label = match self.points.iter().rposition(|p| p.0 == j) {
            Some(n) if self.points[n].1 == Point::Label => Some(n),
            _ => None,
        };
        match (at.block, label) {
            (Some(_), Some(n)) if n >= at.points => Ok(()),
            (Some(_), _) => fault(Rule::AsmBlock, "control leaves asm code before its end"),
            (None, Some(_)) => fault(
                Rule::AsmLabel,
                format!("a jump to {j} from outside its block"),
            ),
            (None, None) => Ok(()),
        }
    }

    /// What a jump calls.
    fn jump_call(&mut self, at: At<'s>, r: &RVal) -> Chk<()> {
        let RVal::Call { f, args, .. } = r else {
            return fault(Rule::AsmJump, "a jump that is no instruction");
        };
        if at.block.is_none() {
            return fault(Rule::AsmCode, "a jump outside asm code");
        }
        if self.k.sig(self.st, &f.callee, &f.evidence).is_some()
            && self.k.instruction(&f.callee).is_none()
        {
            return fault(Rule::AsmJump, "a jump that is no instruction");
        }
        self.call(at, f, args, true)
    }

    /// `end asm [gone..]`, which keeps no flag.
    fn finish(&mut self, at: At<'s>, gone: &[String]) -> Chk<()> {
        let Some(b) = at.block else {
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
        if at.taken {
            return fault(Rule::AsmJump, "a block ends on the way into a label");
        }
        Ok(())
    }

    /// A call, as a jump or not.
    fn call(&mut self, at: At<'s>, f: &Target, args: &[Arg], jumps: bool) -> Chk<()> {
        // a function that is not declared is an error of the call's own check
        match (self.k.instruction(&f.callee), at.block) {
            (None, None) => Ok(()),
            (None, Some(_)) => match self.k.sig(self.st, &f.callee, &f.evidence) {
                Some(sig) if !sig.erased => {
                    fault(Rule::AsmCode, "a call of an ordinary function in asm code")
                }
                _ => Ok(()),
            },
            (Some(_), None) => fault(Rule::AsmInstr, "an instruction is called outside asm code"),
            (Some(_), Some(_)) if at.taken => {
                fault(Rule::AsmJump, "an instruction on the way into a label")
            }
            (Some(Instruction { jump: None, .. }), Some(_)) if jumps => {
                fault(Rule::AsmJump, "an instruction that does not jump as a jump")
            }
            (Some(Instruction { jump: Some(_), .. }), Some(_)) if !jumps => {
                fault(Rule::AsmJump, "a jump that goes nowhere")
            }
            (Some(i), Some(b)) if i.arch != b.arch => fault(
                Rule::AsmInstr,
                format!("an instruction of {} in asm code for {}", i.arch, b.arch),
            ),
            (Some(_), Some(_)) if jumps && args.iter().any(Arg::in_memory) => fault(
                Rule::AsmOperand,
                "a jump with a place in memory as an operand",
            ),
            (Some(_), Some(b)) if !args.iter().all(|a| b.operand(a)) => fault(
                Rule::AsmOperand,
                "an operand is neither a register of the block, what one holds, nor a constant",
            ),
            (Some(_), Some(_)) => Ok(()),
        }
    }

    fn stmt(&mut self, mut at: At<'s>, mut s: &'s Stmt) -> Chk<()> {
        let outer = (self.declared.len(), self.points.len(), self.holds.len());
        loop {
            // what may not stand in asm code, and the rule that says so
            let refused = match s {
                Stmt::Asm { .. } => Some((Rule::AsmCode, "asm code in asm code")),
                Stmt::Assign { r, .. } if !matches!(r, RVal::Term { .. } | RVal::Call { .. }) => {
                    Some((Rule::AsmCode, "a value is computed in asm code"))
                }
                // another release may run a scope's `exit` or give an
                // accessor's place back
                Stmt::Release { x, .. } => {
                    let holds = self.holds[at.holds..].iter().rev();
                    match holds.clone().find(|(y, _)| y == x) {
                        Some((_, true)) => None,
                        _ => Some((
                            Rule::AsmCode,
                            "a borrow from before asm code is released in it",
                        )),
                    }
                }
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
                Stmt::Continue { .. }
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
                | Stmt::Address { .. }
                | Stmt::Clear { .. }
                | Stmt::Hold { .. }
                | Stmt::Labels { .. }
                | Stmt::Branch { .. }
                | Stmt::Goto { .. }
                | Stmt::Jump { .. }
                | Stmt::Absurd { .. } => None,
            };
            if let (Some((rule, detail)), Some(_)) = (refused, at.block) {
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
                    at = At {
                        block: Some(b),
                        taken: at.taken,
                        points: self.points.len(),
                        holds: self.holds.len(),
                    };
                    rest
                }
                Stmt::EndAsm { gone, rest } => {
                    self.finish(at, gone)?;
                    at.block = None;
                    rest
                }
                Stmt::Labels { points, rest } => {
                    if at.block.is_none() {
                        return fault(Rule::AsmLabel, "labels outside asm code");
                    }
                    if at.taken {
                        return fault(Rule::AsmLabel, "labels on the way into a label");
                    }
                    let known = &self.points[at.points..];
                    if points
                        .iter()
                        .any(|(l, _)| known.iter().any(|p| p.0 == l.name))
                    {
                        return fault(Rule::AsmLabel, "two labels of a block have one name");
                    }
                    let names = points.iter().map(|(l, _)| (l.name.as_str(), Point::Label));
                    self.points.extend(names);
                    for (_, body) in points {
                        self.stmt(at, body)?;
                    }
                    rest
                }
                Stmt::Branch { r, taken, rest, .. } => {
                    self.jump_call(at, r)?;
                    self.stmt(At { taken: true, ..at }, taken)?;
                    rest
                }
                Stmt::Goto { r, taken } => {
                    self.jump_call(at, r)?;
                    at.taken = true;
                    taken
                }
                Stmt::Hold { x, rest, .. } => {
                    self.holds.push((x, true));
                    rest
                }
                Stmt::Release { x, rest, .. } => {
                    self.holds.push((x, false));
                    rest
                }
                Stmt::Var { x, ty, rest } => {
                    self.declared.push((x, Some(ty)));
                    rest
                }
                Stmt::EndE { x, rest } => {
                    if at.block.is_some_and(|b| b.contains(x)) {
                        return fault(Rule::AsmReg, "a register of a block ends in it");
                    }
                    self.declared.push((x, None));
                    rest
                }
                Stmt::Assign { r, rest, .. } => {
                    if let RVal::Call { f, args, .. } = r {
                        self.call(at, f, args, false)?;
                    }
                    rest
                }
                Stmt::HoldCall { f, args, rest, .. } => {
                    self.call(at, f, args, false)?;
                    rest
                }
                Stmt::LetE { rest, .. }
                | Stmt::Bind { rest, .. }
                | Stmt::Unpack { rest, .. }
                | Stmt::Destruct { rest, .. }
                | Stmt::Pack { rest, .. }
                | Stmt::Select { rest, .. }
                | Stmt::Address { rest, .. }
                | Stmt::SelectVal { rest, .. }
                | Stmt::Clear { rest, .. }
                | Stmt::Enter { rest, .. }
                | Stmt::OpenAny { body: rest, .. } => rest,
                Stmt::Case { arms, .. } => {
                    for (_, (_, body)) in arms {
                        self.stmt(at, body)?;
                    }
                    break;
                }
                Stmt::CasePlace { arms, .. } => {
                    for (_, body) in arms {
                        self.stmt(at, body)?;
                    }
                    break;
                }
                Stmt::Join { j, body, rest, .. } => {
                    self.stmt(at, body)?;
                    self.points.push((j, Point::Join));
                    rest
                }
                Stmt::Loop { l, body, rest, .. } => {
                    self.points.push((l, Point::Join));
                    self.stmt(at, body)?;
                    self.points.pop();
                    rest
                }
                Stmt::Jump { j, .. } | Stmt::Continue { l: j, .. } | Stmt::Break { l: j, .. } => {
                    self.jump(at, j)?;
                    break;
                }
                Stmt::Ret { .. }
                | Stmt::RetPlaces { .. }
                // no run reaches it
                | Stmt::Absurd { .. } => break,
            };
        }
        self.declared.truncate(outer.0);
        self.points.truncate(outer.1);
        self.holds.truncate(outer.2);
        Ok(())
    }
}
