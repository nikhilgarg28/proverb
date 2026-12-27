//! Asm blocks (`asm.exact`): the instructions between a block's start and
//! end become the lines of one statement, with the registers to load before
//! them and to store after them. The model is `CoreSpec.Erase`'s `asmLine`
//! and `endAsm`.

use super::*;

const U8: Ty = Ty::Int {
    width: 8,
    signed: false,
    size: false,
};

/// How a piece of a block's text ends.
#[derive(Clone, Copy)]
pub(super) enum Exit<'s> {
    /// Control goes on into the label that follows, which is this one.
    Falls(&'s str),
    /// Control never gets there.
    Never,
    /// The block ends.
    Ends,
}

/// The lines of an asm block from one label to the next. `order` is the
/// label's place in the text, 0 for the start of the block.
#[derive(Default)]
struct Piece<'s> {
    order: usize,
    label: &'s str,
    lines: Vec<String>,
}

/// The asm block that a chain is in.
pub(super) struct Block<'s> {
    arch: &'s str,
    inputs: &'s [String],
    new: &'s [String],
    /// The piece the chain is in, and those that are done.
    piece: Piece<'s>,
    done: Vec<(Piece<'s>, Exit<'s>)>,
    /// Each label in scope with its place in the text, the newest last.
    labels: Vec<(&'s str, usize)>,
    /// Where the end of the block is from here: at each group of labels, the
    /// child that has it, the next group last. `None` in a chain that does
    /// not lead there.
    route: Option<Vec<usize>>,
    /// The locals of the registers that the lines so far changed.
    changed: Vec<&'s String>,
    /// The places in memory that the lines so far name.
    memory: Vec<AsmMemory>,
    /// The locals whose storage ends in the block. It ends after the block's
    /// statement, since nothing but the instructions runs in the block.
    ended: Vec<LocalId>,
    /// The number of statements the chain emitted before the block, and the
    /// number of all statements then.
    start: (usize, usize),
}

/// An operand as the assembler writes it.
struct Written<'p> {
    text: String,
    /// The general register that it is, whose parts have names too.
    register: Option<&'p c::Register>,
}

impl From<String> for Written<'_> {
    fn from(text: String) -> Self {
        Self {
            text,
            register: None,
        }
    }
}

/// The name of the lowest `bits` bits of a general register
/// (`asm.instr.text`).
fn part_name(r: &c::Register, bits: u32) -> Option<String> {
    if bits == 64 {
        return Some(r.name.clone());
    }
    let x = r.name.get(1..)?;
    Some(match (&*r.arch, bits) {
        // `r8` to `r15`, then the eight with names of their own
        ("x86_64", _) if x.bytes().all(|b| b.is_ascii_digit()) => match bits {
            32 => format!("{}d", r.name),
            16 => format!("{}w", r.name),
            8 => format!("{}b", r.name),
            _ => return None,
        },
        ("x86_64", 32) => format!("e{x}"),
        ("x86_64", 16) => x.to_owned(),
        ("x86_64", 8) => format!("{}l", x.strip_suffix('x').unwrap_or(x)),
        ("aarch64", 32) => format!("w{x}"),
        _ => return None,
    })
}

/// The text of an instruction with `{x}` replaced by the operand of its
/// parameter `x`, and `{x:32}` by the name of the lowest 32 bits of the
/// register that it is (`asm.instr.text`).
fn instruction_line<'a>(
    text: &str,
    params: impl Iterator<Item = &'a String> + Clone,
    operands: &[Written<'_>],
) -> Result<String> {
    let mut parts = text.split('{');
    let mut line = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let Some((x, after)) = part.split_once('}').filter(|(_, a)| !a.contains('}')) else {
            return Err(unsupported("a brace in an instruction's text"));
        };
        let (x, bits) = match x.split_once(':') {
            Some((x, bits)) => (x, Some(bits)),
            None => (x, None),
        };
        let operand = params.clone().zip(operands).find(|(p, _)| *p == x);
        let written = operand.and_then(|(_, o)| match bits {
            None => Some(o.text.clone()),
            Some(bits) => {
                let bits = bits.parse().ok().filter(|b| *b < 64)?;
                part_name(o.register?, bits)
            }
        });
        let Some(written) = written else {
            return Err(unsupported("an instruction's text that names no operand"));
        };
        line.push_str(&written);
        line.push_str(after);
    }
    Ok(line)
}

/// The number of the label at place `n`, which the assembler reads as a label
/// that may be defined again, since a block can be copied. A number of zeros
/// and ones alone would be read as a binary one, as in `10b`.
fn label_number(n: usize) -> usize {
    20000 + n
}

/// Where `end asm` is in a block's code ([`Block::route`]).
fn route(mut s: &c::Stmt) -> Option<Vec<usize>> {
    loop {
        s = match s {
            c::Stmt::EndAsm { .. } => return Some(vec![]),
            c::Stmt::Labels { points, rest } => {
                let bodies = points.iter().map(|(_, body)| body);
                return [&**rest]
                    .into_iter()
                    .chain(bodies)
                    .enumerate()
                    .find_map(|(i, s)| {
                        let mut r = route(s)?;
                        r.push(i);
                        Some(r)
                    });
            }
            c::Stmt::LetE { rest, .. }
            | c::Stmt::Bind { rest, .. }
            | c::Stmt::Address { rest, .. }
            | c::Stmt::Unpack { rest, .. }
            | c::Stmt::Destruct { rest, .. }
            | c::Stmt::Pack { rest, .. }
            | c::Stmt::Select { rest, .. }
            | c::Stmt::Clear { rest, .. }
            | c::Stmt::Hold { rest, .. }
            | c::Stmt::Release { rest, .. }
            | c::Stmt::EndE { rest, .. }
            | c::Stmt::Var { rest, .. }
            | c::Stmt::Assign { rest, .. }
            | c::Stmt::Branch { rest, .. } => rest,
            _ => return None,
        };
    }
}

/// The label that a way in arrives at: what stands before it runs nothing.
fn way_into(mut s: &c::Stmt) -> Option<&str> {
    loop {
        s = match s {
            c::Stmt::Jump { j, .. } => return Some(j),
            c::Stmt::LetE { rest, .. }
            | c::Stmt::Bind { rest, .. }
            | c::Stmt::Address { rest, .. }
            | c::Stmt::Unpack { rest, .. }
            | c::Stmt::Destruct { rest, .. }
            | c::Stmt::Pack { rest, .. }
            | c::Stmt::Select { rest, .. }
            | c::Stmt::Clear { rest, .. }
            | c::Stmt::Hold { rest, .. }
            | c::Stmt::Release { rest, .. }
            | c::Stmt::EndE { rest, .. }
            | c::Stmt::Var { rest, .. }
            | c::Stmt::Assign {
                r: c::RVal::Term { .. },
                rest,
                ..
            } => rest,
            _ => return None,
        };
    }
}

/// Whether the code takes the address of `q` at run time (`core.rval.addr`).
pub(super) fn uses_address(q: &str, s: &c::Stmt) -> bool {
    let mut found = false;
    c::erase::statements(s, |s, _| {
        found |= matches!(s, c::Stmt::Assign { r: c::RVal::Addr { q: r }, .. } if r == q);
    });
    found
}

impl<'s> Block<'s> {
    /// The storage of a local ends in the block. Each path to the end of the
    /// block may say so.
    pub(super) fn end(&mut self, l: LocalId) {
        if !self.ended.contains(&l) {
            self.ended.push(l);
        }
    }

    /// The operand of a line for a new operand of the block in memory.
    fn operand(&mut self, m: AsmMemory) -> String {
        self.memory.push(m);
        format!("{{{}}}", self.memory.len() - 1)
    }

    /// The piece the chain is in is done.
    pub(super) fn end_piece(&mut self, exit: Exit<'s>) {
        self.done.push((std::mem::take(&mut self.piece), exit));
    }

    /// The lines of the block in the order of its text. Each piece has to go
    /// on into the one that follows it, since the block runs no line that
    /// the program does not have (`asm.exact`).
    fn lines(&mut self) -> Result<Vec<String>> {
        let mut pieces = std::mem::take(&mut self.done);
        pieces.sort_by_key(|(p, _)| p.order);
        let mut out = vec![];
        for (i, (p, exit)) in pieces.iter().enumerate() {
            if p.order != i {
                return Err(unsupported("a label out of its place"));
            }
            let fits = match (exit, pieces.get(i + 1)) {
                (Exit::Falls(l), Some((next, _))) => next.label == *l,
                (Exit::Never, _) => true,
                (Exit::Ends, None) => true,
                _ => false,
            };
            if !fits {
                return Err(unsupported(
                    "asm code that goes on into another label than the program says",
                ));
            }
            if i != 0 {
                out.push(format!("{}:", label_number(i)));
            }
            out.extend_from_slice(&p.lines);
        }
        Ok(out)
    }
}

impl<'p> Fx<'_, 'p> {
    /// `asm arch [inputs] new [new]`.
    pub(super) fn start_asm<'s>(
        &self,
        arch: &'s str,
        inputs: &'s [String],
        new: &'s [String],
        code: &'s c::Stmt,
        out: &[StmtId],
    ) -> Block<'s> {
        Block {
            arch,
            inputs,
            new,
            piece: Piece::default(),
            done: vec![],
            labels: vec![],
            route: route(code),
            changed: vec![],
            memory: vec![],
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

    /// The type of a place, whatever its indices are.
    fn type_at(&mut self, p: &c::Place) -> Result<Ty> {
        Ok(match p {
            c::Place::ElemAt { p, .. } => match self.type_at(p)? {
                Ty::Array { elem, .. } | Ty::Slice { elem } => *elem,
                Ty::Str => U8,
                _ => return Err(unsupported("an element of a place that has none")),
            },
            c::Place::Field { p, f } => {
                let found = match self.type_at(p)? {
                    Ty::Tuple { elems, .. } => elems.get(tuple_index(f)?).cloned(),
                    t => {
                        let mut fields = self.cx.struct_fields(&t)?.into_iter();
                        fields.find(|(name, _)| name == f).map(|(_, t)| t)
                    }
                };
                found.ok_or_else(|| unsupported("a field of a place that has none"))?
            }
            p => match self.place(p)? {
                PlaceL::Whole(_, t) => t,
                _ => return Err(unsupported("an operand in memory that is not whole")),
            },
        })
    }

    /// An address as the assembler of `arch` writes it (`core.asm.mem.at`).
    fn address_text(&mut self, arch: &str, a: &c::AddrSum) -> Result<String> {
        let mut name = |o: &c::Operand| {
            let c::Operand::Copy { p } = o else {
                return Err(unsupported("a part of an address that is no register"));
            };
            let Some(x) = p.register_root() else {
                return Err(unsupported("a part of an address that is no register"));
            };
            Ok(self.register(x)?.name.clone())
        };
        let base = name(&a.base)?;
        let index = match &a.index {
            Some((o, k)) => Some((name(o)?, *k)),
            None => None,
        };
        let n = a.disp;
        Ok(match (arch, index) {
            ("x86_64", Some((_, 16))) => return Err(unsupported("a scale of 16 on x86-64")),
            ("x86_64", index) => {
                let index = index.map_or(String::new(), |(x, k)| format!(" + {x}*{k}"));
                let disp = match n {
                    0 => String::new(),
                    n if n < 0 => format!(" - {}", n.unsigned_abs()),
                    n => format!(" + {n}"),
                };
                format!("[{base}{index}{disp}]")
            }
            ("aarch64", None) if n == 0 => format!("[{base}]"),
            ("aarch64", None) => format!("[{base}, #{n}]"),
            ("aarch64", Some(_)) if n != 0 => {
                return Err(unsupported(
                    "an index and a constant in one address on aarch64",
                ));
            }
            ("aarch64", Some((x, 1))) => format!("[{base}, {x}]"),
            ("aarch64", Some((x, k))) => format!("[{base}, {x}, lsl #{}]", k.ilog2()),
            ("riscv64", None) => format!("{n}({base})"),
            _ => return Err(unsupported("an address of this architecture")),
        })
    }

    /// Name the address of the place `p`, which the program uses at run time,
    /// for the pointer `q`. A slice's is that of its elements.
    pub(super) fn name_pointer(&mut self, q: &str, p: &c::Place) -> Result<()> {
        let PlaceL::Whole(path, t) = self.place(p)? else {
            return Err(unsupported("the address of a place that is not whole"));
        };
        let first = |p: Place| p.element(Index::Literal(0));
        let (path, t) = match t {
            Ty::Slice { elem } | Ty::Array { elem, .. } => (first(path), *elem),
            Ty::Str => (first(path), U8),
            t => (path, t),
        };
        let t = self.rty(&t)?;
        let l = self.temp(RTy::Ptr(Box::new(t)));
        self.emit(Stmt::Assign(Place::local(l), Value::Address(path)));
        self.pointers.insert(q.to_owned(), l);
        Ok(())
    }

    /// Name the pointers of its parameters that a function's signature names
    /// and the body `s` uses at run time (`core.place.ptr.param`).
    pub(super) fn name_signature_pointers(
        &mut self,
        sig: &c::FnSig,
        s: &c::Stmt,
    ) -> Result<Vec<StmtId>> {
        let start = self.stmts.len();
        for need in sig.needs.iter() {
            let Some((x, way)) = &need.place else {
                continue;
            };
            if !uses_address(&need.name, s) {
                continue;
            }
            let root = c::Place::Loc { x: x.clone() };
            let part = way.iter().fold(root, |p, f| c::Place::Field {
                p: Box::new(p),
                f: f.clone(),
            });
            self.name_pointer(&need.name, &part)?;
        }
        Ok((start..self.stmts.len()).map(StmtId).collect())
    }

    /// An operand as the assembler writes it: a register's name, or a
    /// constant in decimal (`asm.operand`), or a place in memory by its
    /// number ([`AsmMemory`]). With `home`, the instruction asks for its
    /// address.
    fn asm_operand(&mut self, b: &mut Block<'_>, a: &CArg, home: bool) -> Result<Written<'p>> {
        let place = match a {
            CArg::Mem { m, p } => {
                let PlaceL::Whole(place, _) = self.place(p)? else {
                    return Err(unsupported("an operand in memory that is not whole"));
                };
                let written = *m == CMode::Mut;
                // One place is the operand of all lines that name it, so what
                // one of them writes is there for the next. A part of a place
                // would be an operand of its own.
                for (n, e) in b.memory.iter_mut().enumerate() {
                    let AsmMemory::Place {
                        place: listed,
                        written: w,
                        home: h,
                    } = e
                    else {
                        continue;
                    };
                    if *listed == place {
                        *w |= written;
                        *h |= home;
                        return Ok(format!("{{{n}}}").into());
                    }
                    let mut steps = listed.path.iter().zip(&place.path);
                    if listed.root == place.root && steps.all(|(x, y)| x == y) {
                        return Err(unsupported(
                            "a place in memory and a part of it in one block",
                        ));
                    }
                }
                return Ok(b
                    .operand(AsmMemory::Place {
                        place,
                        written,
                        home,
                    })
                    .into());
            }
            CArg::MemAt { p, at, .. } => {
                let t = self.type_at(p)?;
                let text = self.address_text(b.arch, &at.sum)?;
                let t = self.rty(&t)?;
                let ty = self.type_id(t);
                return Ok(b.operand(AsmMemory::Address { text, ty }).into());
            }
            CArg::Addr { sum } => return Ok(self.address_text(b.arch, sum)?.into()),
            CArg::Part { ty, p, .. } => {
                let (Some(x), Ty::Int { width, .. }) = (p.register_root(), ty) else {
                    return Err(unsupported("a part of a register"));
                };
                let register = self.register(x)?;
                // the parts of 8 and 16 bits are named as those of 32 there
                let bits = match &*register.arch {
                    "aarch64" => (*width).max(32),
                    // a part has no name of its own there
                    "riscv64" => 64,
                    _ => *width,
                };
                return part_name(register, bits)
                    .map(Written::from)
                    .ok_or_else(|| unsupported("a part of a register"));
            }
            CArg::Mut { p } | CArg::Shr { p } => p,
            CArg::Val {
                o: c::Operand::Copy { p },
            } => p,
            CArg::Val {
                o: c::Operand::Const { c },
            } => {
                let c = constant(c)?;
                // the sign of a constant fills the bits above the 12 that an
                // instruction there has
                if b.arch == "riscv64" {
                    let signed = match c {
                        Operand::U32(n) => i64::from(n as i32),
                        Operand::Integer {
                            bits,
                            value: IntegerValue::Unsigned(n),
                            ..
                        } if bits <= 64 => {
                            let above = 64 - bits;
                            (n as i64) << above >> above
                        }
                        _ => return Err(unsupported("an operand of an instruction")),
                    };
                    return Ok(signed.to_string().into());
                }
                return Ok(match c {
                    Operand::U32(n) | Operand::Char(n) => n.to_string(),
                    Operand::Integer { value, .. } => value.to_string(),
                    Operand::Bool(b) => u8::from(b).to_string(),
                    _ => return Err(unsupported("an operand of an instruction")),
                }
                .into());
            }
            _ => return Err(unsupported("an operand of an instruction")),
        };
        let Some(x) = place.register_root() else {
            return Err(unsupported("an operand of an instruction"));
        };
        let register = self.register(x)?;
        let general = !register.flag && matches!(a, CArg::Mut { .. } | CArg::Shr { .. });
        Ok(Written {
            text: register.name.clone(),
            register: general.then_some(register),
        })
    }

    /// A group of labels. Each child is a piece of the text. The one that
    /// has the end of the block comes last, since what follows the block
    /// follows it.
    pub(super) fn asm_labels<'s>(
        &mut self,
        points: &'s [(c::LabelHead, c::Stmt)],
        rest: &'s c::Stmt,
        asm: &mut Option<Block<'s>>,
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        let Some(b) = asm else {
            return Err(unsupported("labels outside asm code"));
        };
        let mut route = b.route.take();
        let last = route.as_mut().and_then(Vec::pop);
        let outer = b.labels.len();
        let heads = points.iter().map(|(l, _)| (l.name.as_str(), l.order));
        b.labels.extend(heads.rev());
        let scope = b.labels.len();
        let mut children = vec![(0, std::mem::take(&mut b.piece), rest)];
        for (i, (l, body)) in points.iter().enumerate() {
            let piece = Piece {
                order: l.order,
                label: &l.name,
                lines: vec![],
            };
            children.push((i + 1, piece, body));
        }
        // a stable sort, so the others stay in order
        children.sort_by_key(|(i, ..)| Some(*i) == last);
        let names = self.names.clone();
        for (i, piece, s) in children {
            let Some(b) = asm else {
                return Err(unsupported("asm code that ends in two places"));
            };
            b.piece = piece;
            b.labels.truncate(scope);
            b.route = match Some(i) == last {
                true => route.take(),
                false => None,
            };
            self.names.clone_from(&names);
            self.chain(s, asm, out).map_err(|e| e.child(i as u32))?;
        }
        if let Some(b) = asm {
            b.labels.truncate(outer);
        }
        Ok(())
    }

    /// A jump, whose way into its label runs nothing.
    pub(super) fn asm_jump<'s>(
        &mut self,
        asm: &mut Option<Block<'s>>,
        r: &'s c::RVal,
        taken: &'s c::Stmt,
    ) -> Result<()> {
        let Some(b) = asm else {
            return Err(unsupported("a jump outside asm code"));
        };
        let c::RVal::Call { f, args, .. } = r else {
            return Err(unsupported("a jump that is no instruction"));
        };
        let Some(sig) = self.instruction(f) else {
            return Err(unsupported("a jump that is no instruction"));
        };
        let Some(label) = way_into(taken) else {
            return Err(unsupported("a jump that goes nowhere"));
        };
        self.asm_line(b, &sig, args, Some(label))
    }

    /// The line of an instruction's call in the asm block around it, and of
    /// a jump to the label `to`.
    pub(super) fn asm_line<'s>(
        &mut self,
        b: &mut Block<'s>,
        sig: &c::FnSig,
        args: &'s [CArg],
        to: Option<&str>,
    ) -> Result<()> {
        let Some(i) = &sig.instruction else {
            return Err(unsupported("a call in asm code that is no instruction"));
        };
        let mut operands = args
            .iter()
            .zip(&sig.params)
            .map(|(a, (x, _))| {
                let home = c::asm::asks_for_address(self.cx.st, sig, x);
                self.asm_operand(b, a, home)
            })
            .collect::<Result<Vec<_>>>()?;
        match (&i.jump, to) {
            (Some(_), Some(l)) => {
                let Some((_, n)) = b.labels.iter().rev().find(|e| e.0 == l) else {
                    return Err(unsupported("a jump to a label of no block"));
                };
                let to = if b.piece.order < *n { 'f' } else { 'b' };
                operands.push(format!("{}{to}", label_number(*n)).into());
            }
            (None, None) => {}
            _ => return Err(unsupported("a jump that goes nowhere")),
        }
        let params = sig.params.iter().map(|p| &p.0).chain(&i.jump);
        b.piece
            .lines
            .push(instruction_line(&i.text, params, &operands)?);
        b.changed.extend(args.iter().filter_map(|a| match a {
            CArg::Mut {
                p: c::Place::Loc { x },
            } => Some(x),
            _ => None,
        }));
        Ok(())
    }

    /// An asm block that control never leaves.
    pub(super) fn endless_asm(&mut self, b: Block<'_>, out: &mut Vec<StmtId>) -> Result<()> {
        let gone: Vec<String> = b.inputs.iter().chain(b.new).cloned().collect();
        self.asm_statement(b, &gone, out)?;
        out.push(self.emit(Stmt::Unreachable));
        Ok(())
    }

    /// The end of an asm block.
    pub(super) fn end_asm(
        &mut self,
        mut b: Block<'_>,
        gone: &[String],
        out: &mut Vec<StmtId>,
    ) -> Result<()> {
        if b.route.is_none() {
            return Err(unsupported("asm code that ends in two places"));
        }
        b.end_piece(Exit::Ends);
        self.asm_statement(b, gone, out)
    }

    /// The statement of an asm block at its end. Its flags are only what the
    /// block changes, so they are no registers of it.
    fn asm_statement(
        &mut self,
        mut b: Block<'_>,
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
                // LLVM and Cranelift can't give the frame pointer up, and C
                // compilers crash on it or lose what they keep in it
                if ["rbp", "x29", "s0"].contains(&&*register.name) {
                    let what = format!("asm code that uses `{}`", register.name);
                    return Err(unsupported(&what));
                }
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
            lines: b.lines()?,
            registers,
            memory: b.memory,
        };
        out.push(self.emit(Stmt::Asm(asm)));
        for l in b.ended {
            out.push(self.emit(Stmt::End(l)));
        }
        Ok(())
    }
}
