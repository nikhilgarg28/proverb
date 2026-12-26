//! Mutable locals use entry-block storage; SSA temporaries hold scalars or
//! aggregate addresses. Structured exits become explicit terminators. LLVM may
//! promote eligible storage without weakening the checked runtime operations.
use crate::abi::{Abi, Pass, Word, length_end, scalar, small, together};
use proverb_codegen::{
    ASM_SLOT_BYTES, AsmFrame, AsmOperand, AsmSlot, Binding, Prepared, Result, address_operand,
    native_layout::{Layout, align},
    operand_size,
};
use proverb_erase::*;
use std::collections::HashMap;
/// On every function. `probe-stack` makes a function with a frame of a page or
/// more touch each page of it in order, so that a stack overflow always faults
/// on the guard page and never lands beyond it.
const ATTRIBUTES: &str = "\"frame-pointer\"=\"all\" \"probe-stack\"=\"inline-asm\"";

#[derive(Clone)]
struct Val {
    ty: TypeId,
    v: String,
}
struct Lower<'a> {
    p: &'a Program,
    type_ids: &'a HashMap<&'a Type, TypeId>,
    layouts: &'a [Layout],
    f: &'a Function,
    /// Whether to tell LLVM that borrowed slices can be read in full.
    readable: bool,
    abi: Abi,
    allocas: String,
    body: String,
    next: usize,
    locals: Vec<String>,
    loops: HashMap<usize, (String, String)>,
}
/// A piece of a line in an LLVM assembler string.
fn escaped(text: &str) -> String {
    let escape = |c| match c {
        '$' => "$$".to_owned(),
        '"' | '\\' => format!("\\{:02X}", c as u32),
        c => c.to_string(),
    };
    text.chars().map(escape).collect()
}

/// The lines of an asm block as an LLVM assembler string: `$` names an
/// operand of it, and a character of a string literal may need an escape.
/// The places in memory are in the operands from `first` on.
fn assembler(lines: &[String], memory: &[InMemory], first: usize) -> String {
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        if i > 0 {
            out.push_str("\\0A");
        }
        out.push_str(&Asm::text(line, escaped, |n| match &memory[n] {
            InMemory::Frame(InFrame { at, size, .. }) => {
                let operand = first + memory[..n].iter().filter(|m| m.frame().is_some()).count();
                format!("{} {at}${{{operand}}}", operand_size(*size))
            }
            InMemory::Address(text) => escaped(text),
        }));
    }
    out
}

/// An operand in memory of an asm block.
enum InMemory {
    Frame(InFrame),
    /// The memory at an address, as the assembler writes it.
    Address(String),
}

impl InMemory {
    fn frame(&self) -> Option<&InFrame> {
        match self {
            InMemory::Frame(m) => Some(m),
            InMemory::Address(_) => None,
        }
    }
}

/// A place in memory that an asm block names: a whole object of the frame, and
/// the bytes of it that the place is.
///
/// The object is the operand, and the line adds the offset. LLVM needs no
/// register for the address of a whole object. For the address of a part it
/// may take one, which is wrong if the block sets that register before it
/// uses the operand, and impossible if the block uses them all.
struct InFrame {
    object: String,
    object_size: u32,
    at: u32,
    size: u32,
    written: bool,
}

/// The one LLVM instruction that an asm block is (`asm.exact`).
struct AsmCall<'a> {
    text: String,
    /// The registers whose values the call returns, one or a struct of them.
    outputs: Vec<&'a AsmRegister>,
    ty: String,
}

impl<'a> AsmCall<'a> {
    /// `arguments` are the values of the registers that have an input.
    fn new(asm: &'a Asm, arguments: &[String], memory: &[InMemory]) -> Self {
        let changed = || asm.registers.iter().filter(|r| r.changed);
        // A changed register with neither value is only overwritten. One
        // that goes in and is changed has to be an output as well, for LLVM
        // to know that its value is gone. The block may set a register before
        // it uses the address of a place, so `&` keeps that out of all of them.
        let outputs: Vec<_> = changed()
            .filter(|r| r.input.is_some() || r.output.is_some())
            .collect();
        let mut constraints: Vec<String> = outputs
            .iter()
            .map(|r| format!("=&{{{}}}", r.name))
            .collect();
        // A place in memory that is written is read as well: an instruction
        // may write it in part, or not at all.
        let places = || memory.iter().filter_map(InMemory::frame);
        let written = || places().filter(|m| m.written);
        constraints.extend(written().map(|_| "=*m".to_owned()));
        for r in asm.registers.iter().filter(|r| r.input.is_some()) {
            constraints.push(match outputs.iter().position(|o| o.name == r.name) {
                Some(i) => i.to_string(),
                None => format!("{{{}}}", r.name),
            });
        }
        let first_in_memory = constraints.len();
        constraints.extend(places().map(|_| "*m".to_owned()));
        constraints.extend(
            changed()
                .filter(|r| r.input.is_none() && r.output.is_none())
                .map(|r| format!("~{{{}}}", r.name)),
        );
        // The instructions may use any memory whose address the program took.
        if places().count() < memory.len() {
            constraints.push("~{memory}".to_owned());
        }
        constraints.extend(["dirflag", "fpsr", "flags"].map(|f| format!("~{{{f}}}")));
        let ty = match outputs.len() {
            0 => "void".to_owned(),
            1 => "i64".to_owned(),
            n => format!("{{ {} }}", vec!["i64"; n].join(", ")),
        };
        let place = |m: &InFrame| format!("ptr elementtype([{} x i8]) {}", m.object_size, m.object);
        let arguments: Vec<_> = written()
            .map(place)
            .chain(arguments.iter().map(|v| format!("i64 {v}")))
            .chain(places().map(place))
            .collect();
        let text = format!(
            "call {ty} asm sideeffect inteldialect \"{}\", \"{}\"({}) nounwind",
            assembler(&asm.lines, memory, first_in_memory),
            constraints.join(","),
            arguments.join(", ")
        );
        AsmCall { text, outputs, ty }
    }
}

/// An asm block as a function that takes the address of its frame
/// ([`AsmFrame`]). Each object that needs one has it, and the
/// linker keeps one of those that are alike.
pub(crate) fn asm_function(symbol: &str, frame: &AsmFrame<'_>) -> String {
    let asm = frame.asm;
    let slot = |i: usize| {
        format!(
            "getelementptr i8, ptr %frame, i64 {}",
            i as u32 * ASM_SLOT_BYTES
        )
    };
    let mut out = format!("define weak_odr hidden void @{symbol}(ptr %frame) nounwind {{\n");
    let mut arguments = vec![];
    for (i, r) in asm.registers.iter().enumerate() {
        out.push_str(&format!("  %p{i} = {}\n", slot(i)));
        if r.input.is_some() {
            out.push_str(&format!("  %v{i} = load i64, ptr %p{i}\n"));
            arguments.push(format!("%v{i}"));
        }
    }
    // The instructions use memory of the function's own, whose address needs no
    // register, since the block may use them all.
    let copy = |to: &str, from: &str, size: u32| {
        format!("  call void @llvm.memcpy.p0.p0.i64(ptr {to}, ptr {from}, i64 {size}, i1 false)\n")
    };
    let mut memory = vec![];
    for (i, m) in frame.memory.iter().enumerate() {
        let (slot, written) = match m {
            AsmOperand::Copied { slot, written } => (slot, *written),
            &AsmOperand::Home { at, size, written } => {
                out.push_str(&format!(
                    "  %c{i} = getelementptr i8, ptr %frame, i64 {at}\n  %m{i} = load ptr, ptr %c{i}\n"
                ));
                memory.push(InMemory::Frame(InFrame {
                    object: format!("%m{i}"),
                    object_size: size,
                    at: 0,
                    size,
                    written,
                }));
                continue;
            }
            AsmOperand::Address(text) => {
                memory.push(InMemory::Address(text.clone()));
                continue;
            }
        };
        let AsmSlot { at, size, align } = *slot;
        out.push_str(&format!("  %m{i} = alloca [{size} x i8], align {align}\n"));
        out.push_str(&format!(
            "  %c{i} = getelementptr i8, ptr %frame, i64 {at}\n"
        ));
        out.push_str(&copy(&format!("%m{i}"), &format!("%c{i}"), size));
        memory.push(InMemory::Frame(InFrame {
            object: format!("%m{i}"),
            object_size: size,
            at: 0,
            size,
            written,
        }));
    }
    let call = AsmCall::new(asm, &arguments, &memory);
    let result = if call.outputs.is_empty() { "" } else { "%r = " };
    out.push_str(&format!("  {result}{}\n", call.text));
    for (i, m) in frame.memory.iter().enumerate() {
        if let AsmOperand::Copied {
            slot,
            written: true,
        } = m
        {
            out.push_str(&copy(&format!("%c{i}"), &format!("%m{i}"), slot.size));
        }
    }
    for (i, r) in asm.registers.iter().enumerate() {
        if r.output.is_none() {
            continue;
        }
        let at = call.outputs.iter().position(|o| o.name == r.name);
        let at = at.expect("a register that is stored is changed");
        let value = match call.outputs.len() {
            1 => "%r".to_owned(),
            _ => {
                out.push_str(&format!("  %o{i} = extractvalue {} %r, {at}\n", call.ty));
                format!("%o{i}")
            }
        };
        out.push_str(&format!("  store i64 {value}, ptr %p{i}\n"));
    }
    out.push_str("  ret void\n}\n");
    out
}

impl Lower<'_> {
    /// An asm block (`asm.exact`): the inputs are loaded into their
    /// registers, the lines run, and the outputs are stored.
    fn asm(&mut self, asm: &Asm) {
        let inputs = asm.registers.iter().filter_map(|r| r.input.as_ref());
        let arguments: Vec<_> = inputs
            .map(|p| self.operand(&Operand::Read(p.clone())).v)
            .collect();
        let memory: Vec<_> = (asm.memory.iter())
            .map(|m| match m {
                AsmMemory::Place { place, written, .. } => {
                    InMemory::Frame(self.in_frame(place, *written))
                }
                AsmMemory::Address { text, ty } => {
                    let bytes = self.layouts[ty.0].size;
                    InMemory::Address(address_operand(&asm.arch, text, bytes))
                }
            })
            .collect();
        let call = AsmCall::new(asm, &arguments, &memory);
        if call.outputs.is_empty() {
            return self.ins(call.text);
        }
        let result = self.expr(&call.text);
        for (i, r) in call.outputs.iter().enumerate() {
            let Some(p) = &r.output else { continue };
            let v = match call.outputs.len() {
                1 => result.clone(),
                _ => self.expr(format!("extractvalue {} {result}, {i}", call.ty)),
            };
            let (address, ty) = self.place(p);
            self.store(&address, &Val { ty, v });
        }
    }
    /// Where a place that instructions name is in the frame. Core has checked
    /// that it is part of a variable, at offsets that are known
    /// (`core.asm.mem`).
    fn in_frame(&self, p: &Place, written: bool) -> InFrame {
        let Root::Local(l) = p.root else {
            unreachable!("a static in an asm block")
        };
        let mut ty = self.f.locals[l.0].ty;
        let object_size = self.layouts[ty.0].size;
        let mut at = 0;
        for &proj in &p.path {
            let part = self.p.project(ty, proj).unwrap();
            let layout = &self.layouts[ty.0];
            at += match proj {
                Proj::Field(i) => layout.fields[i],
                Proj::Element(Index::Literal(i)) => i as u32 * self.layouts[part.0].size,
                _ => unreachable!("an address that is not known in an asm block"),
            };
            ty = part;
        }
        InFrame {
            object: self.locals[l.0].clone(),
            object_size,
            at,
            size: self.layouts[ty.0].size,
            written,
        }
    }
    fn id(&mut self) -> String {
        let n = self.next;
        self.next += 1;
        format!("v{n}")
    }
    fn ins(&mut self, s: impl AsRef<str>) {
        self.body.push_str("  ");
        self.body.push_str(s.as_ref());
        self.body.push('\n');
    }
    fn expr(&mut self, s: impl AsRef<str>) -> String {
        let n = format!("%{}", self.id());
        self.ins(format!("{n} = {}", s.as_ref()));
        n
    }
    fn label(&mut self, b: &str) {
        self.body.push_str(&format!("{b}:\n"));
    }
    fn jump(&mut self, b: &str) {
        self.ins(format!("br label %{b}"));
    }
    fn type_id(&self, t: Type) -> TypeId {
        self.type_ids[&t]
    }
    /// The address of a value with no bytes.
    fn no_bytes(&self) -> String {
        let at = proverb_codegen::native_layout::no_bytes_address(self.p);
        format!("inttoptr (i64 {} to ptr)", at.cast_signed())
    }
    fn stack(&mut self, t: TypeId) -> String {
        let Layout {
            size, align: least, ..
        } = self.layouts[t.0];
        if size == 0 {
            return self.no_bytes();
        }
        let n = format!("%{}", self.id());
        // Hoist every temporary into the entry block, including loop-body
        // temporaries. Repeated execution must not grow the native stack.
        self.allocas.push_str(&format!(
            "  {n} = alloca [{} x i8], align {}\n",
            align(size, 8).unwrap(),
            least.max(8)
        ));
        n
    }
    fn offset(&mut self, p: &str, n: u32) -> String {
        if n == 0 {
            p.into()
        } else {
            self.expr(format!("getelementptr i8, ptr {p}, i64 {n}"))
        }
    }
    fn load(&mut self, p: &str, t: TypeId) -> Val {
        Val {
            ty: t,
            v: if let Some(s) = scalar(self.p, t) {
                let values = match self.p.types[t.0] {
                    Type::Bool => ", !range !0",
                    _ => "",
                };
                self.expr(format!("load {s}, ptr {p}, align 1{values}"))
            } else {
                p.into()
            },
        }
    }
    /// The length of the slice whose address and length are at `p`.
    fn length(&mut self, p: &str, slice: TypeId) -> String {
        let at = self.offset(p, 8);
        let range = match length_end(self.p, self.layouts, slice) {
            Some(end) => format!(", !range !{{i64 0, i64 {end}}}"),
            None => String::new(),
        };
        self.expr(format!("load i64, ptr {at}, align 1{range}"))
    }
    fn store(&mut self, p: &str, v: &Val) {
        let size = self.layouts[v.ty.0].size;
        if size == 0 {
            return;
        }
        if let Some(s) = scalar(self.p, v.ty) {
            self.ins(format!("store {s} {}, ptr {p}, align 1", v.v));
        } else if let Pass::Words(words) = small(self.p, self.layouts, v.ty) {
            // Move the pieces that calls move, so that no copy cuts a pointer
            // in half. Load them all before storing any, since the source and
            // the destination may overlap.
            let mut moves = vec![];
            for Word { at, ty, pieces } in &words {
                let whole = [(0, ty.clone())];
                let parts = pieces
                    .iter()
                    .map(|(start, n)| (*start, format!("i{}", n * 8)));
                for (start, ty) in whole.into_iter().filter(|_| pieces.is_empty()).chain(parts) {
                    let from = self.offset(&v.v, at + start);
                    let x = self.expr(format!("load {ty}, ptr {from}, align 1"));
                    moves.push((at + start, ty, x));
                }
            }
            for (at, ty, x) in moves {
                let to = self.offset(p, at);
                self.ins(format!("store {ty} {x}, ptr {to}, align 1"));
            }
        } else {
            self.ins(format!(
                "call void @llvm.memmove.p0.p0.i64(ptr {p}, ptr {}, i64 {size}, i1 false)",
                v.v
            ));
        }
    }
    fn zero(&mut self, p: &str, size: u32) {
        if size > 0 {
            self.ins(format!(
                "call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {size}, i1 false)"
            ));
        }
    }
    fn abort(&mut self, message: usize) {
        let err = self.expr("load ptr, ptr @stderr");
        self.ins(format!(
            "call i32 @fputs(ptr @pv_message{message}, ptr {err})"
        ));
        self.ins("call void @abort()");
        self.ins("unreachable");
    }
    fn require(&mut self, condition: &str, message: usize) {
        let yes = self.id();
        let no = self.id();
        self.ins(format!("br i1 {condition}, label %{yes}, label %{no}"));
        self.label(&no);
        self.abort(message);
        self.label(&yes);
    }
    /// An operation's value under its mode, given whether its exact result
    /// `fits` (an `i1`): a checked one aborts with `message` unless it does,
    /// and a flag is the `bool` whether it does not.
    fn overflow(&mut self, mode: Overflow, value: String, fits: &str, message: usize) -> String {
        match mode {
            Overflow::Flag => {
                let overflowed = self.expr(format!("xor i1 {fits}, true"));
                self.expr(format!("zext i1 {overflowed} to i8"))
            }
            Overflow::Checked => {
                self.require(fits, message);
                value
            }
            Overflow::Proved | Overflow::Wrapping => value,
        }
    }
    fn index(&mut self, i: Index) -> String {
        match i {
            Index::Literal(n) => n.to_string(),
            Index::Local(l) | Index::Deref(l) => {
                let place = if matches!(i, Index::Deref(_)) {
                    Place::local(l).deref()
                } else {
                    Place::local(l)
                };
                let (address, ty) = self.place(&place);
                let v = self.load(&address, ty);
                if self.p.types[v.ty.0] == Type::U32 {
                    self.expr(format!("zext i32 {} to i64", v.v))
                } else {
                    v.v
                }
            }
        }
    }
    fn element(&mut self, base: &str, t: TypeId, i: Index) -> (String, TypeId) {
        let (base, t) = match self.p.types[t.0] {
            Type::Array(t, _) => (base.into(), t),
            Type::Slice(t) => (self.expr(format!("load ptr, ptr {base}, align 1")), t),
            _ => unreachable!(),
        };
        let stride = self.layouts[t.0].size;
        if stride == 0 {
            return (self.no_bytes(), t);
        }
        let ix = self.index(i);
        let offset = self.expr(format!("mul i64 {ix}, {stride}"));
        (
            self.expr(format!("getelementptr i8, ptr {base}, i64 {offset}")),
            t,
        )
    }
    /// The variant of the enum of type `ty` at `ptr`, as an `i32`.
    fn variant(&mut self, ptr: &str, ty: TypeId) -> String {
        let Some(null) = self.layouts[ty.0].null else {
            return self.expr(format!("load i32, ptr {ptr}, align 4"));
        };
        let pointer = self.expr(format!("load ptr, ptr {ptr}, align 1"));
        let is_null = self.expr(format!("icmp eq ptr {pointer}, null"));
        self.expr(format!("select i1 {is_null}, i32 {null}, i32 {}", 1 - null))
    }
    /// Store the value into each element of a nonempty array, one at a time.
    /// LLVM turns the loop into a memset or vector stores, and unrolls a short
    /// one. Copying a filled prefix onto the rest instead makes LLVM track
    /// each element as a value of its own, which takes it 30 seconds for
    /// 65,536 elements.
    fn fill(&mut self, base: &str, elem: &Val, count: u64, stride: u32) {
        let [before, body, done, next] = [(); 4].map(|_| self.id());
        self.jump(&before);
        self.label(&before);
        self.jump(&body);
        self.label(&body);
        let i = self.expr(format!("phi i64 [0, %{before}], [%{next}, %{body}]"));
        let offset = self.expr(format!("mul i64 {i}, {stride}"));
        let element = self.expr(format!("getelementptr i8, ptr {base}, i64 {offset}"));
        self.store(&element, elem);
        self.ins(format!("%{next} = add i64 {i}, 1"));
        let last = self.expr(format!("icmp eq i64 %{next}, {count}"));
        self.ins(format!("br i1 {last}, label %{done}, label %{body}"));
        self.label(&done);
    }
    /// The address of a place and its type.
    fn place(&mut self, p: &Place) -> (String, TypeId) {
        let (mut base, mut ty) = match p.root {
            Root::Static(i) => (format!("@pv_s{i}"), self.p.statics[i].ty),
            Root::Local(l) => (self.locals[l.0].clone(), self.f.locals[l.0].ty),
        };
        for &proj in &p.path {
            (base, ty) = match proj {
                Proj::Deref => {
                    let v = self.load(&base, ty);
                    let Type::Pointer(t) = self.p.types[v.ty.0] else {
                        unreachable!()
                    };
                    (v.v, t)
                }
                Proj::Element(i) => self.element(&base, ty, i),
                Proj::Field(i) => (
                    self.offset(&base, self.layouts[ty.0].fields[i]),
                    self.p.project(ty, proj).unwrap(),
                ),
                Proj::Payload { variant, field } => (
                    self.offset(&base, self.layouts[ty.0].variants[variant][field]),
                    self.p.project(ty, proj).unwrap(),
                ),
            };
        }
        (base, ty)
    }
    fn operand(&mut self, o: &Operand) -> Val {
        match *o {
            Operand::Read(ref p) => {
                let (p, t) = self.place(p);
                self.load(&p, t)
            }
            Operand::U32(n) => Val {
                ty: self.type_id(Type::U32),
                v: n.to_string(),
            },
            Operand::Integer {
                bits,
                signed,
                value,
            } => Val {
                ty: self.type_id(if bits == 32 && !signed {
                    Type::U32
                } else {
                    Type::Integer { bits, signed }
                }),
                v: value.to_string(),
            },
            Operand::Char(n) => Val {
                ty: self.type_id(Type::Char),
                v: n.to_string(),
            },
            Operand::Bool(b) => Val {
                ty: self.type_id(Type::Bool),
                v: u8::from(b).to_string(),
            },
            Operand::IsPointer(t) => Val {
                ty: self.type_id(Type::Bool),
                v: u8::from(self.p.is_pointer(t)).to_string(),
            },
            Operand::Unit => Val {
                ty: self.type_id(Type::Unit),
                v: "null".into(),
            },
            Operand::SizeOf(t) => Val {
                ty: self.type_id(self.p.usize_type()),
                v: self.layouts[t.0].size.to_string(),
            },
            Operand::AlignOf(t) => Val {
                ty: self.type_id(self.p.usize_type()),
                v: self.layouts[t.0].align.to_string(),
            },
            Operand::Function(id) => {
                let f = &self.p.functions[id];
                Val {
                    ty: self.type_id(f.pointer_type()),
                    v: format!("@pv_f{id}"),
                }
            }
        }
    }
    fn args(&mut self, args: &[Arg]) -> Vec<Val> {
        args.iter()
            .map(|a| match a {
                Arg::Value(o) => self.operand(o),
                Arg::Shared(p) | Arg::Mutable(p) => {
                    let (v, ty) = self.place(p);
                    Val { ty, v }
                }
            })
            .collect()
    }
    fn chunks(&mut self, v: &Val, n: usize) -> Vec<String> {
        let tmp = self.stack(v.ty);
        self.zero(&tmp, align(self.layouts[v.ty.0].size, 8).unwrap());
        self.store(&tmp, v);
        (0..n)
            .map(|i| {
                let p = self.offset(&tmp, i as u32 * 8);
                self.expr(format!("load i64, ptr {p}, align 8"))
            })
            .collect()
    }
    /// The words of a small value, each read whole. Every byte that means
    /// nothing is zero or left unwritten, never part of a `poison` number,
    /// which would spoil the rest of its word: a new value starts as zeros, and
    /// what is stored in it is what core proved.
    fn words(&mut self, v: &Val, words: &[Word]) -> Vec<String> {
        let mut read = vec![];
        for Word { at, ty, pieces } in words {
            if pieces.is_empty() {
                let from = self.offset(&v.v, *at);
                read.push(self.expr(format!("load {ty}, ptr {from}, align 1")));
                continue;
            }
            let mut word = String::from("0");
            for (start, size) in pieces {
                let from = self.offset(&v.v, at + start);
                let piece = self.expr(format!("load i{}, ptr {from}, align 1", size * 8));
                let piece = self.expr(format!("zext i{} {piece} to {ty}", size * 8));
                let piece = self.expr(format!("shl {ty} {piece}, {}", start * 8));
                word = self.expr(format!("or {ty} {word}, {piece}"));
            }
            read.push(word);
        }
        read
    }
    fn store_words(&mut self, to: &str, words: &[Word], values: &[String]) {
        for (Word { at, ty, pieces }, v) in words.iter().zip(values) {
            if pieces.is_empty() {
                let to = self.offset(to, *at);
                self.ins(format!("store {ty} {v}, ptr {to}, align 8"));
            }
            for (start, size) in pieces {
                let to = self.offset(to, at + start);
                let piece = self.expr(format!("lshr {ty} {v}, {}", start * 8));
                let piece = self.expr(format!("trunc {ty} {piece} to i{}", size * 8));
                self.ins(format!("store i{} {piece}, ptr {to}, align 1", size * 8));
            }
        }
    }
    fn call(&mut self, name: &str, abi: &Abi, result: TypeId, values: &[Val]) -> Val {
        let out = matches!(abi.result, Pass::Pointer).then(|| self.stack(result));
        let mut args = out.iter().cloned().collect::<Vec<_>>();
        for (v, pass) in values.iter().zip(&abi.args) {
            match pass {
                Pass::Void => (),
                Pass::Scalar(_) | Pass::Pointer => args.push(v.v.clone()),
                Pass::Stack(_) => {
                    // A field may be only four-byte aligned. The SysV byval
                    // pointer promises an eight-byte-aligned copy, not extra
                    // alignment on the source field.
                    let ptr = self.stack(v.ty);
                    self.store(&ptr, v);
                    args.push(ptr);
                }
                Pass::Slice(_) => {
                    args.push(self.expr(format!("load ptr, ptr {}, align 1", v.v)));
                    args.push(self.length(&v.v, v.ty));
                }
                Pass::Words(words) => args.extend(self.words(v, words)),
                Pass::Chunks(n) => args.extend(self.chunks(v, *n)),
            }
        }
        let args = abi
            .params()
            .iter()
            .zip(args)
            .map(|(t, v)| format!("{t} {v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let call = format!("call {}{} {name}({args})", abi.convention(), abi.ret());
        let v = if abi.ret() == "void" {
            self.ins(call);
            out.unwrap_or_else(|| "null".into())
        } else {
            let returned = self.expr(call);
            if let Pass::Words(words) = &abi.result {
                let ptr = self.stack(result);
                let values = match &words[..] {
                    [_] => vec![returned],
                    _ => (0..words.len())
                        .map(|i| {
                            let all = together(words);
                            self.expr(format!("extractvalue {all} {returned}, {i}"))
                        })
                        .collect(),
                };
                self.store_words(&ptr, words, &values);
                ptr
            } else if let Pass::Chunks(n) = abi.result {
                let ptr = self.stack(result);
                for i in 0..n {
                    let chunk = if n == 1 {
                        returned.clone()
                    } else {
                        self.expr(format!("extractvalue {{ i64, i64 }} {returned}, {i}"))
                    };
                    let dest = self.offset(&ptr, i as u32 * 8);
                    self.ins(format!("store i64 {chunk}, ptr {dest}, align 8"));
                }
                ptr
            } else {
                returned
            }
        };
        Val { ty: result, v }
    }
    fn return_(&mut self, v: Val) {
        match self.abi.result.clone() {
            Pass::Void => self.ins("ret void"),
            Pass::Pointer => {
                self.store("%a0", &v);
                self.ins("ret void");
            }
            Pass::Scalar(t) => self.ins(format!("ret {t} {}", v.v)),
            Pass::Words(words) => {
                let values = self.words(&v, &words);
                let all = together(&words);
                let result = match &values[..] {
                    [value] => value.clone(),
                    _ => {
                        let mut result = String::from("poison");
                        for (i, (Word { ty, .. }, v)) in words.iter().zip(&values).enumerate() {
                            result =
                                self.expr(format!("insertvalue {all} {result}, {ty} {v}, {i}"));
                        }
                        result
                    }
                };
                self.ins(format!("ret {all} {result}"));
            }
            Pass::Chunks(n) => {
                let chunks = self.chunks(&v, n);
                if n == 1 {
                    self.ins(format!("ret i64 {}", chunks[0]));
                } else {
                    let a = self.expr(format!(
                        "insertvalue {{ i64, i64 }} zeroinitializer, i64 {}, 0",
                        chunks[0]
                    ));
                    let b = self.expr(format!(
                        "insertvalue {{ i64, i64 }} {a}, i64 {}, 1",
                        chunks[1]
                    ));
                    self.ins(format!("ret {{ i64, i64 }} {b}"));
                }
            }
            Pass::Stack(_) | Pass::Slice(_) => unreachable!(),
        }
    }
    fn value(&mut self, v: &Value, expected: TypeId) -> Val {
        match v {
            Value::Use(o) => self.operand(o),
            Value::CharConversion(o) | Value::FloatBitConversion(o) => Val {
                ty: expected,
                v: self.operand(o).v,
            },
            Value::PointerCast(o, t) => Val {
                ty: *t,
                v: self.operand(o).v,
            },
            Value::Slot(size, align) => {
                let size = self.operand(size).v;
                let align = self.operand(align).v;
                let top = self.expr("load i64, ptr @pv_slot_top, align 8");
                // Aligned by its address, whatever the base is aligned to.
                let base = "ptrtoint (ptr @pv_slot_base to i64)";
                let top = self.expr(format!("add i64 {top}, {base}"));
                let mask = self.expr(format!("sub i64 0, {align}"));
                let bump = self.expr(format!("add i64 {top}, {align}"));
                let bump = self.expr(format!("sub i64 {bump}, 1"));
                let at = self.expr(format!("and i64 {bump}, {mask}"));
                let at = self.expr(format!("sub i64 {at}, {base}"));
                let bytes = proverb_erase::SLOT_STACK_BYTES;
                let past = self.expr(format!("icmp ugt i64 {at}, {bytes}"));
                let room = self.expr(format!("sub i64 {bytes}, {at}"));
                let over = self.expr(format!("icmp ugt i64 {size}, {room}"));
                let bad = self.expr(format!("or i1 {past}, {over}"));
                let ok = self.expr(format!("xor i1 {bad}, true"));
                self.require(&ok, 14);
                let end = self.expr(format!("add i64 {at}, {size}"));
                self.ins(format!("store i64 {end}, ptr @pv_slot_top, align 8"));
                Val {
                    ty: expected,
                    v: self.expr(format!("getelementptr i8, ptr @pv_slot_base, i64 {at}")),
                }
            }
            Value::IsNull(o) => {
                let p = self.operand(o).v;
                let null = self.expr(format!("icmp eq ptr {p}, null"));
                Val {
                    ty: expected,
                    v: self.expr(format!("zext i1 {null} to i8")),
                }
            }
            Value::PointerAddress(o) => {
                let p = self.operand(o).v;
                Val {
                    ty: expected,
                    v: self.expr(format!("ptrtoint ptr {p} to i64")),
                }
            }
            // through an empty asm statement: LLVM folds `inttoptr` of a
            // `ptrtoint` back to the pointer, which may lead to other
            // memory than the one that has this address now
            Value::AddressPointer(o) => {
                let at = self.operand(o).v;
                Val {
                    ty: expected,
                    v: self.expr(format!("call ptr asm \"\", \"=r,0\"(i64 {at}) nounwind")),
                }
            }
            Value::TryAlloc(size, align) => {
                let size = self.operand(size).v;
                let align = self.operand(align).v;
                let small = self.expr(format!("icmp ult i64 {align}, 8"));
                let a = self.expr(format!("select i1 {small}, i64 8, i64 {align}"));
                let mask = self.expr(format!("sub i64 {a}, 1"));
                let sum = self.expr(format!("add i64 {size}, {mask}"));
                let keep = self.expr(format!("sub i64 0, {a}"));
                let n = self.expr(format!("and i64 {sum}, {keep}"));
                let fits = self.expr(format!("icmp sgt i64 {n}, 0"));
                let (alloc, fail, done) = (self.id(), self.id(), self.id());
                self.ins(format!("br i1 {fits}, label %{alloc}, label %{fail}"));
                self.label(&alloc);
                let p = self.expr(format!("call ptr @aligned_alloc(i64 {a}, i64 {n})"));
                self.jump(&done);
                self.label(&fail);
                self.jump(&done);
                self.label(&done);
                Val {
                    ty: expected,
                    v: self.expr(format!("phi ptr [{p}, %{alloc}], [null, %{fail}]")),
                }
            }
            Value::EmptyPtr => Val {
                ty: expected,
                v: self.no_bytes(),
            },
            Value::NullPtr => Val {
                ty: expected,
                v: "null".into(),
            },
            Value::SlotMark => Val {
                // the host's `usize`: this backend builds for the host
                ty: self.type_id(self.p.usize_type()),
                v: self.expr("load i64, ptr @pv_slot_top, align 8"),
            },
            Value::Offset(base, bytes) => {
                let base = self.operand(base).v;
                let bytes = self.operand(bytes).v;
                Val {
                    ty: expected,
                    v: self.expr(format!("getelementptr i8, ptr {base}, i64 {bytes}")),
                }
            }
            Value::Address(p) => {
                let (v, t) = self.place(p);
                Val {
                    ty: self.type_id(Type::Pointer(t)),
                    v,
                }
            }
            Value::Load(l) => {
                let p = self.load(&self.locals[l.0].clone(), self.f.locals[l.0].ty);
                let Type::Pointer(t) = self.p.types[p.ty.0] else {
                    unreachable!()
                };
                self.load(&p.v, t)
            }
            Value::Call(id, args) => {
                let values = self.args(args);
                let abi = Abi::function(self.p, self.layouts, *id, false);
                self.call(
                    &format!("@pv_f{id}"),
                    &abi,
                    self.p.functions[*id].result,
                    &values,
                )
            }
            Value::CallPtr(o, args) => {
                let p = self.operand(o);
                let Type::FnPtr(ps, t) = &self.p.types[p.ty.0] else {
                    unreachable!()
                };
                let t = *t;
                let abi = Abi::new(self.p, self.layouts, ps, t, false);
                let args = self.args(args);
                self.call(&p.v, &abi, t, &args)
            }
            Value::Prim(op, mode, a, b) => {
                let a = self.operand(a);
                let b = self.operand(b);
                let ty = scalar(self.p, a.ty).unwrap();
                let signed = matches!(self.p.types[a.ty.0], Type::Integer { signed: true, .. });
                let bits = match self.p.types[a.ty.0] {
                    Type::Integer { bits, .. } => bits,
                    _ => 32,
                };
                let sign = if signed { "s" } else { "u" };
                let v = match op {
                    Op::Add | Op::Sub | Op::Mul => {
                        let (inst, error) = match op {
                            Op::Add => ("add", 0),
                            Op::Sub => ("sub", 1),
                            _ => ("mul", 2),
                        };
                        match mode {
                            Overflow::Checked | Overflow::Flag => {
                                let pair = self.expr(format!("call {{ {ty}, i1 }} @llvm.{sign}{inst}.with.overflow.{ty}({ty} {}, {ty} {})", a.v, b.v));
                                let overflow =
                                    self.expr(format!("extractvalue {{ {ty}, i1 }} {pair}, 1"));
                                let fits = self.expr(format!("xor i1 {overflow}, true"));
                                let value =
                                    self.expr(format!("extractvalue {{ {ty}, i1 }} {pair}, 0"));
                                self.overflow(*mode, value, &fits, error)
                            }
                            // Proved: Core showed the result fits, which is
                            // what `nsw`/`nuw` promise the optimizer.
                            Overflow::Proved => {
                                let flag = if signed { "nsw" } else { "nuw" };
                                self.expr(format!("{inst} {flag} {ty} {}, {}", a.v, b.v))
                            }
                            Overflow::Wrapping => {
                                self.expr(format!("{inst} {ty} {}, {}", a.v, b.v))
                            }
                        }
                    }
                    Op::Div | Op::Mod => {
                        // A zero divisor aborts unless proved absent;
                        // `MIN / -1` aborts when checked and is `MIN` when
                        // wrapping; `MIN % -1` is 0. The instruction is
                        // never given `MIN / -1`, which LLVM leaves undefined.
                        if *mode != Overflow::Proved {
                            let valid = self.expr(format!("icmp ne {ty} {}, 0", b.v));
                            self.require(&valid, 8);
                        }
                        let inst = if *op == Op::Div { "div" } else { "rem" };
                        if signed {
                            let min = IntegerValue::signed_min(bits);
                            let is_min = self.expr(format!("icmp eq {ty} {}, {min}", a.v));
                            let minus_one = self.expr(format!("icmp eq {ty} {}, -1", b.v));
                            if *op == Op::Div && *mode == Overflow::Checked {
                                let overflow = self.expr(format!("and i1 {is_min}, {minus_one}"));
                                let valid = self.expr(format!("xor i1 {overflow}, true"));
                                self.require(&valid, 9);
                            }
                            let divisor =
                                self.expr(format!("select i1 {minus_one}, {ty} 1, {ty} {}", b.v));
                            let r = self.expr(format!("s{inst} {ty} {}, {divisor}", a.v));
                            if *op == Op::Div {
                                let negated = self.expr(format!("sub {ty} 0, {}", a.v));
                                self.expr(format!(
                                    "select i1 {minus_one}, {ty} {negated}, {ty} {r}"
                                ))
                            } else {
                                r
                            }
                        } else {
                            self.expr(format!("u{inst} {ty} {}, {}", a.v, b.v))
                        }
                    }
                    // A shift by a count of any integer type
                    // (issues/ir-primitive-modes.md): `>>` is floor division
                    // by `2^n`; wrapping and proved `<<` give `a * 2^n`
                    // modulo `2^bits`; checked `<<` aborts unless it fits; a
                    // negative count aborts. LLVM's shift is poison at a
                    // count of at least `bits`, so such a count becomes 0 and
                    // its result is chosen apart.
                    Op::Shl | Op::Shr => {
                        let cty = scalar(self.p, b.ty).unwrap();
                        if matches!(self.p.types[b.ty.0], Type::Integer { signed: true, .. }) {
                            let nonnegative = self.expr(format!("icmp sge {cty} {}, 0", b.v));
                            self.require(&nonnegative, 13);
                        }
                        let n = match cty.as_str() {
                            "i64" => b.v.clone(),
                            // A 128-bit count past 64 bits is past every
                            // width: it shifts like `bits`.
                            "i128" => {
                                let wide = self.expr(format!("icmp uge i128 {}, {bits}", b.v));
                                let low = self.expr(format!("trunc i128 {} to i64", b.v));
                                self.expr(format!("select i1 {wide}, i64 {bits}, i64 {low}"))
                            }
                            _ => self.expr(format!("zext {cty} {} to i64", b.v)),
                        };
                        let big = self.expr(format!("icmp uge i64 {n}, {bits}"));
                        let clamped = self.expr(format!("select i1 {big}, i64 0, i64 {n}"));
                        let count = match bits {
                            64 => clamped,
                            128 => self.expr(format!("zext i64 {clamped} to {ty}")),
                            _ => self.expr(format!("trunc i64 {clamped} to {ty}")),
                        };
                        let right = if signed { "ashr" } else { "lshr" };
                        if *op == Op::Shr {
                            let r = self.expr(format!("{right} {ty} {}, {count}", a.v));
                            let fill = if signed {
                                self.expr(format!("ashr {ty} {}, {}", a.v, bits - 1))
                            } else {
                                "0".to_string()
                            };
                            self.expr(format!("select i1 {big}, {ty} {fill}, {ty} {r}"))
                        } else {
                            let r = self.expr(format!("shl {ty} {}, {count}", a.v));
                            let value = self.expr(format!("select i1 {big}, {ty} 0, {ty} {r}"));
                            if matches!(mode, Overflow::Checked | Overflow::Flag) {
                                let back = self.expr(format!("{right} {ty} {r}, {count}"));
                                let exact = self.expr(format!("icmp eq {ty} {back}, {}", a.v));
                                let small = self.expr(format!("xor i1 {big}, true"));
                                let kept = self.expr(format!("and i1 {small}, {exact}"));
                                let zero = self.expr(format!("icmp eq {ty} {}, 0", a.v));
                                let fits = self.expr(format!("or i1 {zero}, {kept}"));
                                self.overflow(*mode, value, &fits, 12)
                            } else {
                                value
                            }
                        }
                    }
                    Op::BitAnd | Op::BitOr | Op::BitXor => {
                        let inst = match op {
                            Op::BitAnd => "and",
                            Op::BitOr => "or",
                            _ => "xor",
                        };
                        self.expr(format!("{inst} {ty} {}, {}", a.v, b.v))
                    }
                    Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                        let op = match (op, signed) {
                            (Op::Eq, _) => "eq",
                            (Op::Ne, _) => "ne",
                            (Op::Lt, true) => "slt",
                            (Op::Lt, false) => "ult",
                            (Op::Le, true) => "sle",
                            (Op::Le, false) => "ule",
                            (Op::Gt, true) => "sgt",
                            (Op::Gt, false) => "ugt",
                            (_, true) => "sge",
                            (_, false) => "uge",
                        };
                        let bit = self.expr(format!("icmp {op} {ty} {}, {}", a.v, b.v));
                        self.expr(format!("zext i1 {bit} to i8"))
                    }
                };
                Val { ty: expected, v }
            }
            Value::Count(op, o) => {
                let x = self.operand(o);
                let ty = scalar(self.p, x.ty).unwrap();
                let n = match op {
                    CountOp::Ones => self.expr(format!("call {ty} @llvm.ctpop.{ty}({ty} {})", x.v)),
                    CountOp::LeadingZeros => {
                        self.expr(format!("call {ty} @llvm.ctlz.{ty}({ty} {}, i1 false)", x.v))
                    }
                    CountOp::TrailingZeros => {
                        self.expr(format!("call {ty} @llvm.cttz.{ty}({ty} {}, i1 false)", x.v))
                    }
                };
                // The count, at most 128, as a `u32`.
                let v = match ty.as_str() {
                    "i32" => n,
                    "i8" | "i16" => self.expr(format!("zext {ty} {n} to i32")),
                    _ => self.expr(format!("trunc {ty} {n} to i32")),
                };
                Val { ty: expected, v }
            }
            Value::Not(o) => {
                let x = self.operand(o);
                let ty = scalar(self.p, x.ty).unwrap();
                let v = if self.p.types[x.ty.0] == Type::Bool {
                    self.expr(format!("xor i8 {}, 1", x.v))
                } else {
                    self.expr(format!("xor {ty} {}, -1", x.v))
                };
                Val { ty: expected, v }
            }
            Value::Neg(mode, o) => {
                let x = self.operand(o);
                let ty = scalar(self.p, x.ty).unwrap();
                let v = match mode {
                    Overflow::Checked | Overflow::Flag => {
                        let pair = self.expr(format!(
                            "call {{ {ty}, i1 }} @llvm.ssub.with.overflow.{ty}({ty} 0, {ty} {})",
                            x.v
                        ));
                        let overflow = self.expr(format!("extractvalue {{ {ty}, i1 }} {pair}, 1"));
                        let fits = self.expr(format!("xor i1 {overflow}, true"));
                        let value = self.expr(format!("extractvalue {{ {ty}, i1 }} {pair}, 0"));
                        self.overflow(*mode, value, &fits, 10)
                    }
                    Overflow::Proved => self.expr(format!("sub nsw {ty} 0, {}", x.v)),
                    Overflow::Wrapping => self.expr(format!("sub {ty} 0, {}", x.v)),
                };
                Val { ty: expected, v }
            }
            Value::Convert(mode, o, to) => {
                let x = self.operand(o);
                let shape = |t: &Type| match *t {
                    Type::U32 => (32, false),
                    Type::Integer { bits, signed } => (bits, signed),
                    _ => unreachable!("verified conversion"),
                };
                let (fb, fs) = shape(&self.p.types[x.ty.0]);
                let (tb, ts) = shape(&self.p.types[to.0]);
                let (from, target) = (format!("i{fb}"), format!("i{tb}"));
                let v = if tb == fb {
                    x.v.clone()
                } else if tb < fb {
                    // A proved conversion keeps the value, so the bits it
                    // drops are zeros or copies of the sign.
                    let fits = match (*mode == Overflow::Proved, fs, ts) {
                        (false, ..) => "",
                        (true, true, true) => " nsw",
                        (true, false, true) => " nuw nsw",
                        (true, _, false) => " nuw",
                    };
                    self.expr(format!("trunc{fits} {from} {} to {target}", x.v))
                } else {
                    let ext = match (*mode == Overflow::Proved, fs, ts) {
                        (true, true, false) => "zext nneg",
                        (_, true, _) => "sext",
                        (_, false, _) => "zext",
                    };
                    self.expr(format!("{ext} {from} {} to {target}", x.v))
                };
                let v = if matches!(mode, Overflow::Checked | Overflow::Flag) {
                    // Compare in a type wide enough for both ranges.
                    let wide = format!("i{}", fb.max(tb) + 1);
                    let ext = if fs { "sext" } else { "zext" };
                    let w = self.expr(format!("{ext} {from} {} to {wide}", x.v));
                    // The target's range, written out: at 128 bits it is
                    // past `i128`.
                    let (lo, hi): (String, String) = if ts {
                        let half = 1u128 << (tb - 1);
                        (format!("-{half}"), (half - 1).to_string())
                    } else {
                        ("0".into(), (u128::MAX >> (128 - tb)).to_string())
                    };
                    let ge = self.expr(format!("icmp sge {wide} {w}, {lo}"));
                    let le = self.expr(format!("icmp sle {wide} {w}, {hi}"));
                    let fits = self.expr(format!("and i1 {ge}, {le}"));
                    self.overflow(*mode, v, &fits, 11)
                } else {
                    v
                };
                Val { ty: expected, v }
            }
            Value::Struct(_, os) | Value::Enum(_, _, os) | Value::Array(os) => {
                let ptr = self.stack(expected);
                self.zero(&ptr, self.layouts[expected.0].size);
                // a union stores no tag (`types.union`), and the zeroed
                // pointer of a nullable enum is already null
                if let Value::Enum(e, tag, _) = v
                    && !self.p.enums[*e].untagged
                    && self.layouts[expected.0].null.is_none()
                {
                    self.ins(format!("store i32 {tag}, ptr {ptr}, align 4"));
                }
                for (i, o) in os.iter().enumerate() {
                    let x = self.operand(o);
                    let offset = match v {
                        Value::Struct(..) => self.layouts[expected.0].fields[i],
                        Value::Enum(_, tag, _) => self.layouts[expected.0].variants[*tag][i],
                        _ => self.layouts[x.ty.0].size * i as u32,
                    };
                    let dest = self.offset(&ptr, offset);
                    self.store(&dest, &x);
                }
                Val {
                    ty: expected,
                    v: ptr,
                }
            }
            Value::ArrayRepeat(o) => {
                let Type::Array(t, count) = self.p.types[expected.0] else {
                    unreachable!()
                };
                let ptr = self.stack(expected);
                let stride = self.layouts[t.0].size;
                if count != 0 && stride != 0 {
                    let elem = self.operand(o);
                    self.fill(&ptr, &elem, count, stride);
                }
                Val {
                    ty: expected,
                    v: ptr,
                }
            }
            Value::Range(place, lo, hi) => {
                let (ptr, ty) = self.place(place);
                let (base, _) = self.element(&ptr, ty, *lo);
                let a = self.index(*lo);
                let b = self.index(*hi);
                let n = self.expr(format!("sub i64 {b}, {a}"));
                let ptr = self.stack(expected);
                self.ins(format!("store ptr {base}, ptr {ptr}, align 8"));
                let len = self.offset(&ptr, 8);
                self.ins(format!("store i64 {n}, ptr {len}, align 8"));
                Val {
                    ty: expected,
                    v: ptr,
                }
            }
            Value::Len(p, _) => {
                let (address, ty) = self.place(p);
                let v = match self.p.types[ty.0] {
                    Type::Array(_, n) => n.to_string(),
                    Type::Slice(_) => self.length(&address, ty),
                    _ => unreachable!(),
                };
                Val { ty: expected, v }
            }
        }
    }
    /// Whether control can reach the statement after this subtree.
    fn stmt(&mut self, id: StmtId) -> bool {
        match self.f.statements[id.0].clone() {
            Stmt::Free(o) => {
                let p = self.operand(&o).v;
                self.ins(format!("call void @free(ptr {p})"));
            }
            Stmt::SlotRelease(mark) => {
                let mark = self.operand(&mark).v;
                self.ins(format!("store i64 {mark}, ptr @pv_slot_top, align 8"));
            }
            Stmt::CopyBytes(dst, src, n) => {
                let dst = self.operand(&dst).v;
                let src = self.operand(&src).v;
                let n = self.operand(&n).v;
                // The ranges never overlap; memmove is the declared form.
                self.ins(format!(
                    "call void @llvm.memmove.p0.p0.i64(ptr {dst}, ptr {src}, i64 {n}, i1 false)"
                ));
            }
            Stmt::MoveBytes(dst, src, n) => {
                let dst = self.operand(&dst).v;
                let src = self.operand(&src).v;
                let n = self.operand(&n).v;
                self.ins(format!(
                    "call void @llvm.memmove.p0.p0.i64(ptr {dst}, ptr {src}, i64 {n}, i1 false)"
                ));
            }
            Stmt::SetBytes(dst, b, n) => {
                let dst = self.operand(&dst).v;
                let b = self.operand(&b).v;
                let n = self.operand(&n).v;
                self.ins(format!(
                    "call void @llvm.memset.p0.i64(ptr {dst}, i8 {b}, i64 {n}, i1 false)"
                ));
            }
            Stmt::Block(ss) => {
                for s in ss {
                    if !self.stmt(s) {
                        return false;
                    }
                }
            }
            Stmt::Assign(p, v) => {
                let (_, t) = self.place(&p);
                let v = self.value(&v, t);
                let (ptr, _) = self.place(&p);
                self.store(&ptr, &v);
            }
            Stmt::If(o, a, b) => {
                let o = self.operand(&o);
                let bit = self.expr(format!("icmp ne i8 {}, 0", o.v));
                let yes = self.id();
                let no = self.id();
                let join = self.id();
                self.ins(format!("br i1 {bit}, label %{yes}, label %{no}"));
                self.label(&yes);
                let yf = self.stmt(a);
                if yf {
                    self.jump(&join);
                }
                self.label(&no);
                let nf = self.stmt(b);
                if nf {
                    self.jump(&join);
                }
                if !yf && !nf {
                    return false;
                }
                self.label(&join);
            }
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseMove(_, arms)
            | Stmt::CaseShared(_, arms) => {
                let (saved, ty) = match &self.f.statements[id.0] {
                    Stmt::Case(o, _) => {
                        let value = self.operand(o);
                        let slot = self.stack(value.ty);
                        self.store(&slot, &value);
                        (slot, value.ty)
                    }
                    Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                        self.place(p)
                    }
                    _ => unreachable!(),
                };
                let tag = self.variant(&saved, ty);
                let join = self.id();
                let invalid = self.id();
                let blocks = arms.iter().map(|_| self.id()).collect::<Vec<_>>();
                let cases = arms
                    .iter()
                    .zip(&blocks)
                    .map(|(a, b)| format!("i32 {}, label %{b}", a.variant))
                    .collect::<Vec<_>>()
                    .join(" ");
                // The tag is checked apart from the choice of an arm, so an
                // arm proved impossible leaves no test behind.
                let (dispatch, never) = (self.id(), self.id());
                let valid = self.expr(format!("icmp ult i32 {tag}, {}", arms.len()));
                self.ins(format!(
                    "br i1 {valid}, label %{dispatch}, label %{invalid}"
                ));
                self.label(&invalid);
                self.abort(6);
                self.label(&dispatch);
                self.ins(format!("switch i32 {tag}, label %{never} [ {cases} ]"));
                self.label(&never);
                self.ins("unreachable");
                let mut falls = false;
                for (a, b) in arms.iter().zip(&blocks) {
                    self.label(b);
                    for (i, l) in a.binds.iter().enumerate() {
                        let p = self.offset(&saved, self.layouts[ty.0].variants[a.variant][i]);
                        let field = self.f.locals[l.0].ty;
                        let v = if matches!(self.f.statements[id.0], Stmt::CaseShared(..)) {
                            let Type::Pointer(t) = self.p.types[field.0] else {
                                unreachable!()
                            };
                            Val {
                                ty: field,
                                v: if self.layouts[t.0].size == 0 {
                                    self.no_bytes()
                                } else {
                                    p
                                },
                            }
                        } else {
                            self.load(&p, field)
                        };
                        self.store(&self.locals[l.0].clone(), &v);
                    }
                    if self.stmt(a.body) {
                        falls = true;
                        self.jump(&join);
                    }
                }
                if !falls {
                    return false;
                }
                self.label(&join);
            }
            Stmt::Loop(id, body) => {
                let head = self.id();
                let exit = self.id();
                self.loops.insert(id, (head.clone(), exit.clone()));
                self.jump(&head);
                self.label(&head);
                if self.stmt(body) {
                    self.jump(&head);
                }
                self.loops.remove(&id);
                if !self
                    .f
                    .statements
                    .iter()
                    .any(|s| matches!(s,Stmt::Break(l) if *l==id))
                {
                    return false;
                }
                self.label(&exit);
            }
            Stmt::Break(l) => {
                self.jump(&self.loops[&l].1.clone());
                return false;
            }
            Stmt::Continue(l) => {
                self.jump(&self.loops[&l].0.clone());
                return false;
            }
            Stmt::Return(o) => {
                let v = self.operand(&o);
                self.return_(v);
                return false;
            }
            Stmt::Unreachable => {
                self.ins("unreachable");
                return false;
            }
            Stmt::Asm(asm) => self.asm(&asm),
            Stmt::Abort => {
                self.abort(4);
                return false;
            }
            Stmt::End(_) => (),
            Stmt::Assert(o) => {
                let o = self.operand(&o);
                let bit = self.expr(format!("icmp ne i8 {}, 0", o.v));
                self.require(&bit, 3);
            }
            Stmt::Store(l, o) => {
                let p = self.load(&self.locals[l.0].clone(), self.f.locals[l.0].ty);
                let v = self.operand(&o);
                self.store(&p.v, &v);
            }
        }
        true
    }
    fn arguments(&mut self) -> Vec<Val> {
        self.f
            .params
            .iter()
            .map(|a| {
                let ty = self.f.locals[a.local.0].ty;
                if a.mode == Mode::Value {
                    self.load(&self.locals[a.local.0].clone(), ty)
                } else {
                    Val {
                        ty,
                        v: self.locals[a.local.0].clone(),
                    }
                }
            })
            .collect()
    }
    fn setup(&mut self) {
        for l in &self.f.locals {
            let ptr = self.stack(l.ty);
            self.locals.push(ptr);
        }
        let mut next = usize::from(matches!(self.abi.result, Pass::Pointer));
        for (a, pass) in self.f.params.iter().zip(self.abi.args.clone()) {
            if matches!(pass, Pass::Void) {
                continue;
            }
            let ptr = self.locals[a.local.0].clone();
            let ty = self.f.locals[a.local.0].ty;
            if a.mode != Mode::Value {
                let place = if matches!(pass, Pass::Slice(_)) {
                    // The descriptor's address stays in this function: erasure
                    // returns a slice, and what is around one, by value.
                    self.ins(format!("store ptr %a{next}, ptr {ptr}, align 8"));
                    let len = self.offset(&ptr, 8);
                    next += 1;
                    self.ins(format!("store i64 %a{next}, ptr {len}, align 8"));
                    ptr
                } else {
                    format!("%a{next}")
                };
                if self.readable
                    && let Type::Slice(element) = self.p.types[ty.0]
                {
                    self.readable(&place, ty, element);
                }
                self.locals[a.local.0] = place;
                next += 1;
                continue;
            }
            match pass {
                Pass::Scalar(_) | Pass::Pointer | Pass::Stack(_) => {
                    self.store(
                        &ptr,
                        &Val {
                            ty,
                            v: format!("%a{next}"),
                        },
                    );
                    next += 1;
                }
                Pass::Words(words) => {
                    let values: Vec<_> = (next..next + words.len())
                        .map(|i| format!("%a{i}"))
                        .collect();
                    self.store_words(&ptr, &words, &values);
                    next += words.len();
                }
                Pass::Chunks(n) => {
                    for i in 0..n {
                        let p = self.offset(&ptr, i as u32 * 8);
                        self.ins(format!("store i64 %a{}, ptr {p}, align 8", next + i));
                    }
                    next += n;
                }
                Pass::Void | Pass::Slice(_) => unreachable!(),
            }
        }
    }
    /// Tells LLVM that every element of a borrowed slice can be read, so that
    /// it may load several elements before a loop knows it needs them all.
    ///
    /// Only a function that runs a loop says so. A small one such as `get`
    /// has no use for it, and once inlined into the loop of its caller it
    /// would repeat the statement in every iteration. LLVM takes that for a
    /// write, and does not vectorize a loop that writes and can stop early.
    fn readable(&mut self, slice: &str, ty: TypeId, element: TypeId) {
        let size = self.layouts[element.0].size;
        if size == 0 {
            return;
        }
        let elements = self.expr(format!("load ptr, ptr {slice}, align 1"));
        let len = self.length(slice, ty);
        let bytes = self.expr(format!("mul nuw nsw i64 {len}, {size}"));
        self.ins(format!(
            "call void @llvm.assume(i1 true) [ \"dereferenceable\"(ptr {elements}, i64 {bytes}) ]"
        ));
    }
    fn finish(self, name: &str, linkage: &str) -> String {
        let params = self
            .abi
            .params()
            .iter()
            .enumerate()
            .map(|(i, t)| format!("{t} %a{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "define {linkage} {}{} {name}({params}) {ATTRIBUTES} {{\nentry:\n{}{}\n}}\n",
            self.abi.convention(),
            self.abi.ret(),
            self.allocas,
            self.body
        )
    }
}
pub(crate) fn function(
    prepared: &Prepared<'_>,
    layouts: &[Layout],
    type_ids: &HashMap<&Type, TypeId>,
    readable: bool,
    id: usize,
) -> Result<String> {
    let p = prepared.program();
    let f = &p.functions[id];
    if f.body.is_none() && !prepared.called().contains(&id) {
        return Ok(String::new());
    }
    let make = |foreign| Lower {
        p,
        type_ids,
        layouts,
        f,
        readable,
        abi: Abi::function(p, layouts, id, foreign),
        allocas: String::new(),
        body: String::new(),
        next: 0,
        locals: vec![],
        loops: HashMap::new(),
    };
    let mut l = make(false);
    l.setup();
    if let Some(body) = f.body {
        if l.stmt(body) {
            l.abort(7);
        }
    } else {
        let args = l.arguments();
        let v = match &prepared.options().bindings[&f.name] {
            Binding::AllocU32 => {
                let ptr = l.expr("call ptr @malloc(i64 4)");
                let ok = l.expr(format!("icmp ne ptr {ptr}, null"));
                l.require(&ok, 5);
                Val {
                    ty: f.result,
                    v: ptr,
                }
            }
            Binding::InitU32 => {
                l.store(&args[0].v, &args[1]);
                Val {
                    ty: f.result,
                    v: "null".into(),
                }
            }
            Binding::ReadU32 | Binding::TakeU32 => l.load(&args[0].v, f.result),
            Binding::AlignedAlloc => {
                // C11 takes only a nonzero multiple of the alignment as the
                // size; any block of at least the size asked for meets the
                // contract.
                let zero = l.expr(format!("icmp eq i64 {}, 0", args[1].v));
                let n = l.expr(format!("select i1 {zero}, i64 1, i64 {}", args[1].v));
                let mask = l.expr(format!("sub i64 {}, 1", args[0].v));
                let pair = l.expr(format!(
                    "call {{ i64, i1 }} @llvm.uadd.with.overflow.i64(i64 {n}, i64 {mask})"
                ));
                let over = l.expr(format!("extractvalue {{ i64, i1 }} {pair}, 1"));
                let fits = l.expr(format!("xor i1 {over}, true"));
                l.require(&fits, 5);
                let sum = l.expr(format!("extractvalue {{ i64, i1 }} {pair}, 0"));
                let keep = l.expr(format!("xor i64 {mask}, -1"));
                let size = l.expr(format!("and i64 {sum}, {keep}"));
                let ptr = l.expr(format!(
                    "call ptr @aligned_alloc(i64 {}, i64 {size})",
                    args[0].v
                ));
                let ok = l.expr(format!("icmp ne ptr {ptr}, null"));
                l.require(&ok, 5);
                Val {
                    ty: f.result,
                    v: ptr,
                }
            }
            Binding::Free => {
                l.ins(format!("call void @free(ptr {})", args[0].v));
                Val {
                    ty: f.result,
                    v: "null".into(),
                }
            }
            Binding::External(s) => {
                // What C sees of a value starts at the value's address.
                let args = args
                    .iter()
                    .zip(&f.params)
                    .map(|(arg, param)| match p.c_value(arg.ty) {
                        (path, seen) if param.mode == Mode::Value && !path.is_empty() => {
                            l.load(&arg.v, seen)
                        }
                        _ => arg.clone(),
                    })
                    .collect::<Vec<_>>();
                let abi = Abi::function(p, layouts, id, true);
                let (path, seen) = p.c_value(f.result);
                let value = l.call(&format!("@{s}"), &abi, seen, &args);
                if path.is_empty() {
                    value
                } else {
                    let ptr = l.stack(f.result);
                    l.store(&ptr, &value);
                    l.load(&ptr, f.result)
                }
            }
        };
        l.return_(v);
    }
    let mut text = l.finish(&format!("@pv_f{id}"), "internal");
    if f.body.is_some() && !f.linkage.is_internal() {
        let mut l = make(true);
        l.setup();
        let args = l.arguments();
        let v = l.call(
            &format!("@pv_f{id}"),
            &Abi::function(p, layouts, id, false),
            f.result,
            &args,
        );
        l.return_(v);
        let (name, linkage) = match &f.linkage {
            Linkage::Export(n) => (format!("@{n}"), ""),
            _ => (format!("@pv_c{id}"), "internal"),
        };
        text.push_str(&l.finish(&name, linkage));
    }
    Ok(text)
}
