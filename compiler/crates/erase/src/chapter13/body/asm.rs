//! Asm blocks (`asm.exact`): the instructions between a block's start and
//! end become the lines of one statement, with the registers to load before
//! them and to store after them. The model is `CoreSpec.Erase`'s `asmLine`
//! and `endAsm`.

use super::*;

/// The asm block that a chain is in.
pub(super) struct Block<'s> {
    arch: &'s str,
    inputs: &'s [String],
    new: &'s [String],
    lines: Vec<String>,
    /// The locals of the registers that the lines so far changed.
    changed: Vec<&'s String>,
    /// The locals whose storage ends in the block. It ends after the block's
    /// statement, since nothing but the instructions runs in the block.
    ended: Vec<LocalId>,
    /// The number of statements the chain emitted before the block, and the
    /// number of all statements then.
    start: (usize, usize),
}

/// The text of an instruction with `{x}` replaced by the operand of its
/// parameter `x` (`asm.instr`).
fn instruction_line<'a>(
    text: &str,
    params: impl Iterator<Item = &'a String> + Clone,
    operands: &[String],
) -> Result<String> {
    let mut parts = text.split('{');
    let mut line = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let Some((x, after)) = part.split_once('}').filter(|(_, a)| !a.contains('}')) else {
            return Err(unsupported("a brace in an instruction's text"));
        };
        let Some((_, operand)) = params.clone().zip(operands).find(|(p, _)| *p == x) else {
            return Err(unsupported("an instruction's text that names no operand"));
        };
        line.push_str(operand);
        line.push_str(after);
    }
    Ok(line)
}

impl Block<'_> {
    /// The storage of a local ends in the block.
    pub(super) fn end(&mut self, l: LocalId) {
        self.ended.push(l);
    }
}

impl<'p> Fx<'_, 'p> {
    /// `asm arch [inputs] new [new]`.
    pub(super) fn start_asm<'s>(
        &self,
        arch: &'s str,
        inputs: &'s [String],
        new: &'s [String],
        out: &[StmtId],
    ) -> Block<'s> {
        Block {
            arch,
            inputs,
            new,
            lines: vec![],
            changed: vec![],
            ended: vec![],
            start: (out.len(), self.stmts.len()),
        }
    }

    /// The machine instruction that a call runs (`asm.instr`), as its
    /// signature.
    pub(super) fn instruction(&self, f: &c::Target) -> Option<std::borrow::Cow<'p, c::FnSig>> {
        let Callee::Fn { g } = &f.callee else {
            return None;
        };
        self.cx.signature(g).filter(|sig| sig.instruction.is_some())
    }

    fn register_place(&mut self, x: &str) -> Result<(Place, Ty)> {
        match self.place(&c::Place::Loc { x: x.into() })? {
            PlaceL::Whole(path, t) => Ok((path, t)),
            _ => Err(unsupported("a register that is not whole")),
        }
    }

    /// The register that a local of an asm block is in: the one that the
    /// first type argument of its type names (`Kernel.registerOf`).
    fn register(&mut self, x: &str) -> Result<&'p c::Register> {
        let (_, t) = self.register_place(x)?;
        let found = match &t {
            Ty::Named { name, args, .. }
                if self.cx.enums.get(&**name).is_some_and(|d| d.in_register) =>
            {
                match args.first() {
                    Some(Ty::Named { name, .. }) => self
                        .cx
                        .structs
                        .get(&**name)
                        .and_then(|d| d.register.as_ref()),
                    _ => None,
                }
            }
            _ => None,
        };
        found.ok_or_else(|| unsupported("a register of no register's type"))
    }

    /// Where a register's local stores what the register holds: the one
    /// payload of its union with a runtime field (`asm.reg`).
    fn register_payload(&mut self, x: &str) -> Result<Place> {
        let (_, t) = self.register_place(x)?;
        for (v, fields) in self.cx.enum_variants(&t)? {
            let mut stored = false;
            for t in &fields {
                stored |= self.rty(t).is_ok_and(|t| t.is_runtime());
            }
            if stored {
                let p = c::Place::Field {
                    p: Box::new(c::Place::Payload {
                        p: Box::new(c::Place::Loc { x: x.into() }),
                        variant: v,
                    }),
                    f: "0".into(),
                };
                if let PlaceL::Whole(path, _) = self.place(&p)? {
                    return Ok(path);
                }
                break;
            }
        }
        Err(unsupported("a register that holds nothing"))
    }

    /// An operand as the assembler writes it: a register's name, or a
    /// constant in decimal (`asm.operand`).
    fn asm_operand(&mut self, a: &CArg) -> Result<String> {
        let place = match a {
            CArg::Mut { p } | CArg::Shr { p } => p,
            CArg::Val {
                o: c::Operand::Copy { p },
            } => p,
            CArg::Val {
                o: c::Operand::Const { c },
            } => {
                return Ok(match constant(c)? {
                    Operand::U32(n) | Operand::Char(n) => n.to_string(),
                    Operand::Integer { value, .. } => value.to_string(),
                    Operand::Bool(b) => u8::from(b).to_string(),
                    _ => return Err(unsupported("an operand of an instruction")),
                });
            }
            _ => return Err(unsupported("an operand of an instruction")),
        };
        let Some(x) = place.register_root() else {
            return Err(unsupported("an operand of an instruction"));
        };
        Ok(self.register(x)?.name.clone())
    }

    /// The line of an instruction's call in the asm block around it.
    pub(super) fn asm_line<'s>(
        &mut self,
        b: &mut Block<'s>,
        sig: &c::FnSig,
        args: &'s [CArg],
    ) -> Result<()> {
        let operands = args
            .iter()
            .map(|a| self.asm_operand(a))
            .collect::<Result<Vec<_>>>()?;
        let text = sig.instruction.as_ref().map_or("", |i| &i.text);
        let params = sig.params.iter().map(|p| &p.0);
        b.lines.push(instruction_line(text, params, &operands)?);
        b.changed.extend(args.iter().filter_map(|a| match a {
            CArg::Mut {
                p: c::Place::Loc { x },
            } => Some(x),
            _ => None,
        }));
        Ok(())
    }

    /// The statement of an asm block at its end. Its flags are only what the
    /// block changes, so they are no registers of it.
    pub(super) fn end_asm(
        &mut self,
        b: Block<'_>,
        gone: &[String],
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        if b.start != (out.len(), self.stmts.len()) {
            return Err(unsupported("something that runs in asm code"));
        }
        let mut registers = vec![];
        for x in b.inputs.iter().chain(b.new) {
            let register = self.register(x)?;
            if register.flag {
                continue;
            }
            let input = match b.inputs.contains(x) {
                true => Some(self.register_payload(x)?),
                false => None,
            };
            let changed = b.changed.contains(&x);
            let output = match changed && !gone.contains(x) {
                true => Some(self.register_payload(x)?),
                false => None,
            };
            if input.is_some() || changed {
                registers.push(AsmRegister {
                    name: register.name.clone(),
                    input,
                    output,
                    changed,
                });
            }
        }
        let asm = Asm {
            arch: b.arch.to_owned(),
            lines: b.lines,
            registers,
        };
        out.push(self.emit(Stmt::Asm(asm)));
        for l in b.ended {
            out.push(self.emit(Stmt::End(l)));
        }
        Ok(())
    }
}
