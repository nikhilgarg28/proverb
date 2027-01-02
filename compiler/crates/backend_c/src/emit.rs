use super::*;

struct Emit<'p> {
    p: &'p Program,
    layouts: &'p [Layout],
    f: &'p Function,
    out: String,
    depth: usize,
    next: usize,
    borrowed: Vec<bool>,
    readers: &'p [AtomicBool],
    stores: &'p AtomicBool,
    locals: Vec<String>,
    loops: Vec<Loop>,
    switches: usize,
    folds: fold::Folds,
    folded: Option<(LocalId, String)>,
}
struct Loop {
    id: usize,
    switches: usize,
    tail: Option<StmtId>,
    break_label: bool,
    continue_label: bool,
}

/// The registers that can hold the address of a place in memory of an asm
/// block, in the order they are taken: first those that a function doesn't
/// have to preserve.
fn address_registers(arch: &str) -> &'static [&'static str] {
    match arch {
        "x86_64" => &[
            "r11", "r10", "r9", "r8", "rdi", "rsi", "rcx", "rdx", "rax", "rbx", "r12", "r13",
            "r14", "r15",
        ],
        "aarch64" => &[
            "x17", "x16", "x15", "x14", "x13", "x12", "x11", "x10", "x9", "x8", "x7", "x6", "x5",
            "x4", "x3", "x2", "x1", "x0", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26",
            "x27", "x28",
        ],
        "riscv64" => &[
            "t6", "t5", "t4", "t3", "t2", "t1", "t0", "a7", "a6", "a5", "a4", "a3", "a2", "a1",
            "a0", "ra", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
        ],
        _ => &[],
    }
}

/// The address in a register, as the lines have it.
fn address(arch: &str, register: &str) -> String {
    match arch {
        "riscv64" => format!("0({register})"),
        _ => format!("[{register}]"),
    }
}

impl<'p> Emit<'p> {
    /// An asm block: a local in each register, by the extension of GCC and
    /// Clang that ties one to a register at an asm statement, around the
    /// block's lines.
    fn asm(&mut self, asm: &Asm) {
        self.line("{");
        self.depth += 1;
        let (mut outputs, mut inputs, mut clobbers) = (vec![], vec![], vec!["\"cc\"".to_owned()]);
        for r in &asm.registers {
            let local = format!("pv_{}", r.name);
            match (&r.input, r.changed, &r.output) {
                (None, _, None) => {
                    clobbers.push(format!("\"{}\"", r.name));
                    continue;
                }
                (Some(_), false, _) => inputs.push(format!("\"r\"({local})")),
                (Some(_), true, _) => outputs.push(format!("\"+r\"({local})")),
                (None, _, Some(_)) => outputs.push(format!("\"=r\"({local})")),
            }
            let value = r
                .input
                .as_ref()
                .map_or(String::new(), |p| format!(" = {}", self.place(p)));
            self.line(format!(
                "register uint64_t {local} __asm__(\"{}\"){value};",
                r.name
            ));
        }
        // GCC and Clang write a place in memory in the other syntax than the
        // lines have. So its address is in a register that the block leaves
        // alone, and the lines name that one.
        let mut free = address_registers(&asm.arch)
            .iter()
            .filter(|n| asm.registers.iter().all(|r| r.name != **n));
        let mut operands = vec![];
        let layouts = match asm.memory.is_empty() {
            true => vec![],
            false => native_layout::layouts(self.p).expect("the program has been laid out"),
        };
        for (n, m) in asm.memory.iter().enumerate() {
            let (p, written) = match m {
                AsmMemory::Place { place, written, .. } => (place, *written),
                AsmMemory::Address { text, ty } => {
                    operands.push(address_operand(&asm.arch, text, layouts[ty.0].size));
                    // the instructions may use any memory that has an address
                    if !clobbers.iter().any(|c| c == "\"memory\"") {
                        clobbers.push("\"memory\"".into());
                    }
                    continue;
                }
            };
            let Some(register) = free.next() else {
                self.line("#error \"asm code that leaves no register for a place in memory\"");
                break;
            };
            let place = self.place(p);
            self.line(format!(
                "register void *pv_m{n} __asm__(\"{register}\") = (void *)&{place};"
            ));
            inputs.push(format!("\"r\"(pv_m{n})"));
            match written {
                true => outputs.push(format!("\"+m\"({place})")),
                false => inputs.push(format!("\"m\"({place})")),
            }
            let size = layouts[self.p.place_ty(self.f, p).0].size;
            operands.push(address_operand(
                &asm.arch,
                &address(&asm.arch, register),
                size,
            ));
        }
        let (before, after) = match asm.arch.as_str() {
            "x86_64" => (Some(".intel_syntax noprefix"), Some(".att_syntax prefix")),
            // The contracts say which extensions the CPU has to have.
            "riscv64" => (
                Some(".option push\n.option arch, +zba, +zbb, +zbs"),
                Some(".option pop"),
            ),
            _ => (None, None),
        };
        let lines = before
            .into_iter()
            .map(str::to_owned)
            .chain(asm.lines.iter().map(|l| {
                Asm::text(l, str::to_owned, |n| {
                    operands.get(n).cloned().unwrap_or_default()
                })
            }))
            .chain(after.map(str::to_owned))
            // `%` names an operand of the statement
            .map(|l| {
                format!(
                    "\"{}\\n\"",
                    l.escape_default().to_string().replace('%', "%%")
                )
            })
            .collect::<Vec<_>>()
            .join(" ");
        self.line(format!(
            "__asm__ __volatile__ ({lines} : {} : {} : {});",
            outputs.join(", "),
            inputs.join(", "),
            clobbers.join(", ")
        ));
        for r in &asm.registers {
            if let Some(p) = &r.output {
                self.line(format!("{} = pv_{};", self.place(p), r.name));
            }
        }
        self.depth -= 1;
        self.line("}");
    }
    fn line(&mut self, s: impl AsRef<str>) {
        for _ in 0..self.depth {
            self.out.push_str("  ");
        }
        self.out.push_str(s.as_ref());
        self.out.push('\n');
    }
    fn local(&self, id: LocalId) -> String {
        let name = &self.locals[id.0];
        if self.borrowed[id.0] {
            format!("(*{name})")
        } else {
            name.clone()
        }
    }
    fn index(&self, i: Index) -> String {
        match i {
            Index::Literal(n) => format!("UINT64_C({n})"),
            Index::Local(id) => self.local(id),
            Index::Deref(id) => self.read(&Place::local(id).deref()),
        }
    }
    fn place(&self, p: &Place) -> String {
        let (mut out, mut indirect) = match p.root {
            Root::Static(i) => (names::data(self.p, i), None),
            Root::Local(id) => (
                self.local(id),
                self.borrowed[id.0].then(|| self.locals[id.0].clone()),
            ),
        };
        let mut ty = self.p.root_ty(self.f, p.root);
        for &proj in &p.path {
            let base = indirect.take();
            out = match proj {
                Proj::Deref => {
                    let dereferenced = format!("(*({out}))");
                    indirect = Some(format!("({out})"));
                    dereferenced
                }
                Proj::Element(ix) => match base {
                    Some(base) => format!("{base}->data[{}]", self.index(ix)),
                    None => format!("{out}.data[{}]", self.index(ix)),
                },
                Proj::Field(field) => {
                    let Type::Struct(s) = self.p.types[ty.0] else {
                        unreachable!()
                    };
                    let field = field_name(self.p, s, field);
                    match base {
                        Some(base) => format!("{base}->{field}"),
                        None => format!("{out}.{field}"),
                    }
                }
                Proj::Payload { .. } | Proj::Tag => within(self.p, out, ty, &[proj]),
            };
            ty = self.p.project(ty, proj).expect("verified place");
        }
        out
    }
    /// Internal calls can forward a view as a normal borrow or slice.
    /// The pointed-to bytes may belong to a different C type even if
    /// this function contains no cast. Keep place expressions as lvalues
    /// for addressing, but copy the representation for the access itself.
    fn indirect(&self, p: &Place) -> bool {
        if matches!(p.root, Root::Local(id) if self.borrowed[id.0]) {
            return true;
        }
        let mut ty = self.p.root_ty(self.f, p.root);
        for &proj in &p.path {
            if matches!(proj, Proj::Deref)
                || matches!(proj, Proj::Element(_) if matches!(self.p.types[ty.0],Type::Slice(_)))
            {
                return true;
            }
            ty = self.p.project(ty, proj).expect("verified place");
        }
        false
    }

    fn read(&self, p: &Place) -> String {
        let place = self.place(p);
        if self.indirect(p) {
            let t = self.p.place_ty(self.f, p);
            if !self.p.zero_sized(t) {
                self.readers[t.0].store(true, Ordering::Relaxed);
                return format!("pv_read{}(&({place}))", t.0);
            }
        }
        place
    }

    fn store(&self, ty: TypeId, dst: &str, src: &str) -> String {
        self.stores.store(true, Ordering::Relaxed);
        match self.p.types[ty.0] {
            Type::U32
            | Type::Integer {
                bits: 8 | 16 | 32 | 64,
                ..
            }
            | Type::Char
            | Type::Bool
            | Type::Float(_) => {
                format!("pv_store_scalar({}, &({dst}), {src});", c_type(self.p, ty))
            }
            _ => format!("pv_store_bytes(&({dst}), &{src}, sizeof {src});"),
        }
    }

    fn write(&mut self, p: &Place, value: &str) {
        let dst = self.place(p);
        if self.indirect(p) {
            let ty = self.p.place_ty(self.f, p);
            let t = c_type(self.p, ty);
            // Evaluate the RHS once, including when the regions overlap.
            let put = self.store(ty, &dst, "pv_value");
            self.line(format!("{{ {t} pv_value = {value}; {put} }}"));
        } else {
            self.line(format!("{dst} = {value};"));
        }
    }
    fn operand(&self, o: &Operand) -> String {
        match *o {
            Operand::Read(ref p) => {
                if let Some((id, expression)) = &self.folded
                    && p.as_local() == Some(*id)
                {
                    return expression.clone();
                }
                self.read(p)
            }
            // A zero-sized type has no C declaration; by the layout rule it
            // has size 0 and alignment 1. `layout_assertions` checks the
            // others against the rule where the C compiler lays them out.
            Operand::SizeOf(t) | Operand::AlignOf(t) | Operand::OffsetOf(t, _) => {
                layout_word(self.p, o, t)
            }
            Operand::SpareOf(t, part) => spare_word(self.layouts, t, part),
            Operand::EnumOf(t, i) => enum_word(self.p, self.layouts, t, i),
            Operand::Function(id) => c_function(self.p, id),
            Operand::ForeignFn(id) => {
                format!("((pv_foreign){})", foreign::foreign_name(self.p, id))
            }
            Operand::Address(_) => unreachable!("only the value of a static has it"),
            Operand::Integer { .. } => constant(o),
            Operand::U32(n) => format!("UINT32_C({n})"),
            Operand::Bool(b) => b.to_string(),
            Operand::Char(n) => format!("UINT32_C({n})"),
            Operand::Unit => "(void)0".into(),
        }
    }
    /// A binary primitive operation; comparisons other than `==`, `!=`
    /// and `<` have been rewritten to those.
    fn prim(&self, op: Op, mode: Overflow, a: &Operand, b: &Operand) -> String {
        let ty = &self.p.types[self.operand_ty(a).0];
        let (x, mut y) = (self.operand(a), self.operand(b));
        if let Some((bits, signed)) = integer_tag(ty)
            && bits < 128
        {
            let literal_count = match *b {
                Operand::Integer { value, .. } => Some(value.bits()),
                Operand::U32(n) => Some(u128::from(n)),
                _ => None,
            };
            if !signed && let Some(count) = literal_count.filter(|&n| n < u128::from(bits)) {
                if op == Op::Shr {
                    return format!("((uint{bits}_t)({x} >> {count}))");
                }
                if op == Op::Shl && matches!(mode, Overflow::Proved | Overflow::Wrapping) {
                    return format!("((uint{bits}_t)((uintmax_t)({x}) << {count}))");
                }
            }
            let op = match (mode, op, signed) {
                (Overflow::Proved, Op::Add, _) | (Overflow::Wrapping, Op::Add, false) => Some("+"),
                (Overflow::Proved, Op::Sub, _) | (Overflow::Wrapping, Op::Sub, false) => Some("-"),
                (Overflow::Proved, Op::Mul, _) | (Overflow::Wrapping, Op::Mul, false) => Some("*"),
                (Overflow::Proved, Op::Div, _) => Some("/"),
                (Overflow::Proved, Op::Mod, false) => Some("%"),
                _ => None,
            };
            if let Some(op) = op {
                // Small unsigned operands promote to signed int on common
                // targets. An unsigned carrier keeps wrapping products and
                // subtraction defined before truncation to the result width.
                let prefix = if signed { "" } else { "u" };
                return if !signed && mode == Overflow::Wrapping {
                    format!("((uint{bits}_t)((uintmax_t)({x}) {op} (uintmax_t)({y})))")
                } else {
                    format!("(({prefix}int{bits}_t)({x} {op} {y}))")
                };
            }
        }
        // A shift's count is clamped first; `>>` has one form in every mode.
        if matches!(op, Op::Shl | Op::Shr) {
            let (bits, signed) = integer_tag(&self.p.types[self.operand_ty(b).0])
                .expect("the verifier checks a shift count is an integer");
            y = format!("pv_count_{}{bits}({y})", if signed { "i" } else { "u" });
        }
        let mode = if op == Op::Shr {
            Overflow::Checked
        } else {
            mode
        };
        let name = match op {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            Op::Div => "div",
            Op::Mod => "mod",
            Op::Shl => "shl",
            Op::Shr => "shr",
            Op::BitAnd => "band",
            Op::BitOr => "bor",
            Op::BitXor => "bxor",
            Op::Eq => "eq",
            Op::Ne => "ne",
            Op::Lt => "lt",
            Op::Le | Op::Gt | Op::Ge => unreachable!("rewritten to <"),
        };
        match integer_tag(ty) {
            // 128-bit integers have helpers for every operation; a proved one
            // is its checked one, which cannot abort on the inputs it is given.
            Some((128, signed)) => {
                let suffix = match mode {
                    Overflow::Wrapping => "_w",
                    Overflow::Flag => "_o",
                    Overflow::Checked | Overflow::Proved => "",
                };
                format!(
                    "pv_{name}{suffix}_{}128({x}, {y})",
                    if signed { "i" } else { "u" }
                )
            }
            Some((bits, signed))
                if !op.is_comparison() && !matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor) =>
            {
                format!(
                    "pv_{name}{}_{}{bits}({x}, {y})",
                    mode_suffix(mode),
                    if signed { "i" } else { "u" }
                )
            }
            _ => {
                let c = match op {
                    Op::BitAnd => "&",
                    Op::BitOr => "|",
                    Op::BitXor => "^",
                    Op::Eq => "==",
                    Op::Ne => "!=",
                    Op::Lt => "<",
                    _ => unreachable!("arithmetic on a non-integer"),
                };
                format!("({x} {c} {y})")
            }
        }
    }
    fn value(&self, v: &Value) -> String {
        match v {
            Value::Use(o) | Value::CharConversion(o) | Value::FloatBitConversion(o) => {
                self.operand(o)
            }
            Value::ArrayRepeat(_) => unreachable!("repetition is emitted at its assignment"),
            Value::Array(os) => format!(
                "{{ .data = {{{}}} }}",
                os.iter()
                    .map(|o| self.operand(o))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Value::Range(place, lo, hi) => {
                let root = self.p.place_ty(self.f, place);
                let t = match self.p.types[root.0] {
                    Type::Array(t, _) | Type::Slice(t) | Type::Pointer(t) => t,
                    _ => unreachable!(),
                };
                let lo = self.index(*lo);
                let hi = self.index(*hi);
                let address = if self.p.zero_sized(t) || self.p.zero_sized(root) {
                    "PV_NO_BYTES".into()
                } else {
                    let data = match self.p.types[root.0] {
                        Type::Pointer(_) => format!("({})", self.place(place)),
                        _ => format!("({}).data", self.place(place)),
                    };
                    // Checked Core only lends immutable statics by shared reference.
                    let data = if place.path.is_empty() && matches!(place.root, Root::Static(_)) {
                        format!("(({} *){data})", c_type(self.p, t))
                    } else {
                        data
                    };
                    // An empty slice may carry a null data pointer.
                    format!("({lo} == 0 ? {data} : {data} + {lo})")
                };
                let bits = self.p.pointer_bits();
                format!("{{ .data = {address}, .len = (uint{bits}_t)({hi} - {lo}) }}")
            }
            Value::SliceData(p) => format!("((void *)({}).data)", self.place(p)),
            Value::Len(p, bits) => match self.p.types[self.p.place_ty(self.f, p).0] {
                Type::Array(_, n) => format!("UINT{bits}_C({n})"),
                Type::Slice(_) => format!("({}).len", self.place(p)),
                _ => unreachable!(),
            },
            Value::CallPtr(o, args) => {
                let Type::FnPtr(params, _) = &self.p.types[self.operand_ty(o).0] else {
                    unreachable!()
                };
                let args = self.arguments(args, params.iter().map(|(_, t)| *t));
                format!("({})({args})", self.operand(o))
            }
            Value::Prim(op, mode, a, b) => {
                // `a > b` is `b < a`, `a <= b` is `!(b < a)`, `a >= b` is `!(a < b)`.
                let (op, a, b, negate) = match op {
                    Op::Gt => (Op::Lt, b, a, false),
                    Op::Le => (Op::Lt, b, a, true),
                    Op::Ge => (Op::Lt, a, b, true),
                    _ => (*op, a, b, false),
                };
                let e = self.prim(op, *mode, a, b);
                if negate { format!("(!{e})") } else { e }
            }
            Value::Count(op, o) => {
                let (bits, _) = integer_tag(&self.p.types[self.operand_ty(o).0]).unwrap();
                let f = match op {
                    CountOp::Ones => "ones",
                    CountOp::LeadingZeros => "lz",
                    CountOp::TrailingZeros => "tz",
                };
                format!("pv_{f}_u{bits}({})", self.operand(o))
            }
            Value::Not(o) => match integer_tag(&self.p.types[self.operand_ty(o).0]) {
                Some((bits, signed)) => format!(
                    "pv_not_{}{bits}({})",
                    if signed { "i" } else { "u" },
                    self.operand(o)
                ),
                None => format!("(!{})", self.operand(o)),
            },
            Value::Neg(mode, o) => {
                let (bits, _) = integer_tag(&self.p.types[self.operand_ty(o).0]).unwrap();
                format!("pv_neg{}_i{bits}({})", mode_suffix(*mode), self.operand(o))
            }
            Value::Convert(mode, o, to) => {
                let tag = |t: TypeId| {
                    let (bits, signed) = integer_tag(&self.p.types[t.0]).unwrap();
                    format!("{}{bits}", if signed { "i" } else { "u" })
                };
                format!(
                    "pv_conv{}_{}_{}({})",
                    mode_suffix(*mode),
                    tag(self.operand_ty(o)),
                    tag(*to),
                    self.operand(o)
                )
            }
            Value::Call(id, args) => {
                let f = &self.p.functions[*id];
                let args = self.arguments(args, f.params.iter().map(|q| f.locals[q.local.0].ty));
                format!("{}({args})", c_function(self.p, *id))
            }
            Value::Struct(id, fields) => {
                let name = names::aggregate(self.p, false, *id);
                let fs = fields
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !self.p.zero_sized(self.p.structs[*id].fields[*i].ty))
                    .map(|(i, o)| format!(".{} = {}", field_name(self.p, *id, i), self.operand(o)))
                    .collect::<Vec<_>>();
                format!(
                    "({name}){{{}}}",
                    if fs.is_empty() {
                        "0".into()
                    } else {
                        fs.join(", ")
                    }
                )
            }
            Value::Enum(id, v, fields) => {
                let name = names::aggregate(self.p, true, *id);
                let member = names::variant(self.p, *id, *v);
                let ty = self.p.types.iter().position(|t| *t == Type::Enum(*id));
                let layout = &self.layouts[ty.expect("the type of an enum")];
                let mut parts = match number(self.p, *id, layout) {
                    Some(tag) => stored(self.p, *id, *v, tag),
                    None => vec![],
                };
                // a union stores no tag (`types.union`)
                if self.p.enums[*id].tag.is_some() {
                    parts.push(format!(".tag = {}", names::tag(self.p, *id, *v)));
                }
                let types = &self.p.enums[*id].variants[*v].fields;
                for (i, o) in fields.iter().enumerate() {
                    if !self.p.zero_sized(types[i]) {
                        parts.push(format!(".payload.{member}.f{i} = {}", self.operand(o)));
                    }
                }
                // The C declaration omits variants with no stored fields.
                // Initialize storage without naming an absent member.
                if parts.is_empty() {
                    parts.push("0".into());
                }
                format!("({name}){{{}}}", parts.join(", "))
            }
            Value::Address(p) => {
                if self.p.zero_sized(self.p.place_ty(self.f, p)) {
                    "PV_NO_BYTES".into()
                } else if matches!(p.root, Root::Static(_)) {
                    // Checked Core only reads an immutable static through
                    // its address (a member table, for one).
                    let t = self.p.place_ty(self.f, p);
                    format!("(({} *)&({}))", c_type(self.p, t), self.place(p))
                } else {
                    format!("&({})", self.place(p))
                }
            }
            Value::Load(id) => self.read(&Place::local(*id).deref()),
            Value::PointerAddress(o) => format!("((uintptr_t)({}))", self.operand(o)),
            Value::PointerCast(o, t) => format!("(({})({}))", c_type(self.p, *t), self.operand(o)),
            Value::Slot(size, align) => {
                format!("pv_slot({}, {})", self.operand(size), self.operand(align))
            }
            Value::IsNull(o) => format!("(({}) == NULL)", self.operand(o)),
            Value::AddressPointer(o) => format!("pv_pointer_at({})", self.operand(o)),
            Value::TryAlloc(size, align) => {
                let size = self.operand(size);
                let align = self.operand(align);
                // Unsigned rounding wraps to zero on overflow for power-of-two
                // alignment. Do not call C with a zero or oversized allocation.
                let a = format!(
                    "((size_t)({align}) < sizeof(void*) ? sizeof(void*) : (size_t)({align}))"
                );
                let n = format!("(((size_t)({size}) + ({a} - 1)) & ~({a} - 1))");
                format!("({n} && {n} <= PTRDIFF_MAX ? aligned_alloc({a}, {n}) : NULL)")
            }
            Value::EmptyPtr => "PV_NO_BYTES".into(),
            Value::NullPtr => "NULL".into(),
            Value::SlotMark => "pv_slot_mark()".into(),
            Value::StartThread(run, arg) => {
                let id = self.operand_ty(run).0;
                format!("pv_start{id}({}, {})", self.operand(run), self.operand(arg))
            }
            Value::JoinThread(thread) => format!("pv_thread_join({})", self.operand(thread)),
            // Even adding zero to a null pointer is undefined in C. A
            // synthetic run can have many cells with byte stride zero.
            Value::PointerTag(p, n) => format!(
                "pv_pointer_tag({}, {}, 0)",
                self.operand(p),
                self.operand(n)
            ),
            Value::PointerClear(p, n) => format!(
                "pv_pointer_tag({}, 0, {})",
                self.operand(p),
                self.operand(n)
            ),
            Value::Offset(base, bytes) => {
                let base = self.operand(base);
                let bytes = self.operand(bytes);
                format!(
                    "(({bytes}) == 0 ? (void *)({base}) : (void *)((unsigned char *)({base}) + ({bytes})))"
                )
            }
        }
    }
    /// The arguments of a call whose parameters have the types `params`. A
    /// zero-sized one is not passed.
    fn arguments(&self, args: &[Arg], params: impl Iterator<Item = TypeId>) -> String {
        args.iter()
            .zip(params)
            .enumerate()
            .filter(|(_, (_, t))| !self.p.zero_sized(*t))
            .map(|(i, (a, _))| match a {
                a if self.copied(a).is_some() => format!("pv_arg{i}"),
                Arg::Value(o) => self.operand(o),
                Arg::Moved(p) => self.operand(&Operand::Read(p.clone())),
                Arg::Shared(p) | Arg::Mutable(p) => format!("&({})", self.place(p)),
            })
            .collect::<Vec<_>>()
            .join(", ")
    }
    fn copied<'a>(&self, a: &'a Arg) -> Option<(TypeId, &'a Place)> {
        copied_argument(self.p, self.f, &self.borrowed, a)
    }
    fn operand_ty(&self, o: &Operand) -> TypeId {
        match *o {
            Operand::Read(ref p) => self.p.place_ty(self.f, p),
            Operand::Function(id) => {
                let f = &self.p.functions[id];
                TypeId(self.p.types.iter().position(|t| matches!(t, Type::FnPtr(ps,r) if *r == f.result && ps == &f.params.iter().map(|p| (p.mode,f.locals[p.local.0].ty)).collect::<Vec<_>>())).unwrap())
            }
            ref scalar => {
                let ty = match *scalar {
                    Operand::U32(_) => Type::U32,
                    Operand::Integer { bits, signed, .. } => Type::Integer { bits, signed },
                    Operand::Bool(_) => Type::Bool,
                    Operand::Char(_) => Type::Char,
                    Operand::ForeignFn(_) => Type::ForeignFn,
                    Operand::Unit => Type::Unit,
                    Operand::SizeOf(_) | Operand::AlignOf(_) | Operand::OffsetOf(_, _) => {
                        self.p.usize_type()
                    }
                    _ => unreachable!(),
                };
                TypeId(self.p.types.iter().position(|t| *t == ty).unwrap())
            }
        }
    }
    /// The address of an atomic step and the type of its value, which for a
    /// `bool` is its byte.
    fn atomic_place(&self, at: &Place) -> (String, String) {
        let ty = self.p.place_ty(self.f, at);
        let at = self.place(at);
        if self.p.types[ty.0] == Type::Bool {
            (format!("(unsigned char *)&({at})"), "unsigned char".into())
        } else {
            (format!("&({at})"), c_type(self.p, ty))
        }
    }
    /// An atomic step other than an exchange with a condition. The order of
    /// one that reads and is no acquire is completed by `PV_READ_FIRST`
    /// (`mach.thread`).
    fn atomic(
        &mut self,
        op: AtomicOp,
        order: Order,
        old: Option<&Place>,
        at: &Place,
        value: Option<&Operand>,
    ) {
        let (at, ty) = self.atomic_place(at);
        let value = value.map(|v| format!("({ty})({})", self.operand(v)));
        let value = value.unwrap_or_default();
        let Some(old) = old else {
            self.line(format!(
                "__atomic_store_n({at}, {value}, {});",
                c_write_order(order)
            ));
            return;
        };
        let order = c_order(order);
        let builtin = match op {
            AtomicOp::Load => {
                let old = self.place(old);
                self.line(format!("{old} = __atomic_load_n({at}, {order});"));
                self.read_first(order, &old);
                return;
            }
            AtomicOp::Min | AtomicOp::Max => {
                let keeps = if op == AtomicOp::Min { "<" } else { ">" };
                let old = self.place(old);
                self.line("{");
                self.depth += 1;
                self.line(format!("{ty} pv_with = {value};"));
                self.line(format!(
                    "{ty} pv_found = __atomic_load_n({at}, __ATOMIC_RELAXED);"
                ));
                self.line(format!(
                    "while (!__atomic_compare_exchange_n({at}, &pv_found, pv_found {keeps} pv_with ? pv_found : pv_with, 1, {order}, __ATOMIC_RELAXED)) {{}}"
                ));
                self.line(format!("{old} = pv_found;"));
                self.read_first(order, "pv_found");
                self.depth -= 1;
                self.line("}");
                return;
            }
            AtomicOp::Swap => "exchange_n",
            AtomicOp::Add => "fetch_add",
            AtomicOp::Sub => "fetch_sub",
            AtomicOp::And => "fetch_and",
            AtomicOp::Or => "fetch_or",
            AtomicOp::Xor => "fetch_xor",
            AtomicOp::Store | AtomicOp::CompareExchange | AtomicOp::Fence => {
                unreachable!("a step that gives no old value")
            }
        };
        let old = self.place(old);
        self.line(format!(
            "{old} = __atomic_{builtin}({at}, {value}, {order});"
        ));
        self.read_first(order, &old);
    }
    fn read_first(&mut self, order: &str, value: &str) {
        if matches!(order, "PV_RELAXED" | "PV_RELEASE") {
            self.line(format!("PV_READ_FIRST({value});"));
        }
    }
    fn stmt(&mut self, id: StmtId) {
        let s = &self.f.statements[id.0];
        match s {
            Stmt::Block(ss) => self.block(ss),
            Stmt::Assign(p, v) => {
                let copies: Vec<_> = match v {
                    Value::Call(_, args) | Value::CallPtr(_, args) => args
                        .iter()
                        .enumerate()
                        .filter_map(|(i, a)| self.copied(a).map(|(t, p)| (i, t, p)))
                        .collect(),
                    _ => vec![],
                };
                if !copies.is_empty() {
                    self.line("{");
                    self.depth += 1;
                    for &(i, t, p) in &copies {
                        self.line(format!(
                            "{} pv_arg{i} = {};",
                            c_type(self.p, t),
                            self.read(p)
                        ));
                    }
                }
                if self.p.zero_sized(self.p.place_ty(self.f, p)) {
                    if matches!(v, Value::Call(..) | Value::CallPtr(..)) {
                        self.line(format!("{};", self.value(v)));
                    }
                } else if let Value::ArrayRepeat(o) = v {
                    let Type::Array(t, n) = self.p.types[self.p.place_ty(self.f, p).0] else {
                        unreachable!()
                    };
                    let dst = self.place(p);
                    self.line("{");
                    self.depth += 1;
                    self.line(format!(
                        "{} pv_elem = {};",
                        c_type(self.p, t),
                        self.operand(o)
                    ));
                    let put = if self.indirect(p) {
                        self.store(t, &format!("{dst}.data[pv_i]"), "pv_elem")
                    } else {
                        format!("{dst}.data[pv_i] = pv_elem;")
                    };
                    // This array has storage, so its length is bounded by
                    // the native layout's i32::MAX byte limit.
                    self.line(format!(
                        "for (uint32_t pv_i = 0; pv_i < UINT32_C({n}); ++pv_i) {put}"
                    ));
                    self.depth -= 1;
                    self.line("}");
                } else {
                    let value = if matches!(v, Value::Array(_) | Value::Range(..)) {
                        format!(
                            "({}){}",
                            c_type(self.p, self.p.place_ty(self.f, p)),
                            self.value(v)
                        )
                    } else {
                        self.value(v)
                    };
                    self.write(p, &value);
                }
                if !copies.is_empty() {
                    self.depth -= 1;
                    self.line("}");
                }
            }
            Stmt::If(o, a, b) => self.conditional("if", o, *a, *b),
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseMove(_, arms)
            | Stmt::CaseShared(_, arms) => {
                let tmp = self.next;
                self.next += 1;
                self.line("{");
                self.depth += 1;
                let ty = match s {
                    Stmt::Case(o, _) => self.operand_ty(o),
                    Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                        self.p.place_ty(self.f, p)
                    }
                    _ => unreachable!(),
                };
                let Type::Enum(id) = self.p.types[ty.0] else {
                    unreachable!("verified case")
                };
                let layouts = self.layouts;
                let number = number(self.p, id, &layouts[ty.0]);
                let bits = match number {
                    Some(tag) => 8 * tag.read(),
                    None => self.p.tag_bits(id).expect("verified case"),
                };
                let copied = match s {
                    Stmt::Case(o, _) => Some(self.operand(o)),
                    Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) if self.indirect(p) => {
                        Some(self.read(p))
                    }
                    _ => None,
                };
                let source = match (copied, s) {
                    (Some(value), _) => {
                        // without a number to read, only a bound field uses it
                        let unused = if bits == 0 { " PV_UNUSED" } else { "" };
                        let ty = c_type(self.p, ty);
                        self.line(format!("{ty} pv_case{tmp}{unused} = {value};"));
                        format!("pv_case{tmp}")
                    }
                    (
                        None,
                        Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _),
                    ) => format!("({})", self.place(p)),
                    _ => unreachable!(),
                };
                let tag = match number {
                    Some(_) => format!("{source}.payload.pv_tag.pv_n"),
                    None => format!("{source}.tag"),
                };
                let variant = if bits == 0 {
                    // one variant at most has values
                    "0".into()
                } else if matches!(s, Stmt::CaseShared(p,_) if self.indirect(p)) {
                    // Only read the tag. Borrow the payload in place.
                    self.line(format!("uint{bits}_t pv_tag{tmp}; memcpy(&pv_tag{tmp}, &({tag}), sizeof pv_tag{tmp});"));
                    format!("pv_tag{tmp}")
                } else {
                    tag
                };
                let held = number.and_then(|tag| tag.held);
                self.line(format!("switch ({variant}) {{"));
                self.depth += 1;
                self.switches += 1;
                for arm in arms {
                    if held == Some(arm.variant) {
                        self.line("default:");
                    } else if number.is_none_or(|tag| tag.values[arm.variant].is_some()) {
                        let tag = names::tag(self.p, id, arm.variant);
                        self.line(format!("case {tag}:"));
                    } else {
                        // a variant without values (`layout.enum.absent`)
                        continue;
                    }
                    self.depth += 1;
                    let variant = names::variant(self.p, id, arm.variant);
                    for (field, id) in arm
                        .binds
                        .iter()
                        .enumerate()
                        .filter(|(_, id)| !self.p.zero_sized(self.f.locals[id.0].ty))
                    {
                        let member = format!("{source}.payload.{variant}.f{field}");
                        let value = if matches!(s, Stmt::CaseShared(..)) {
                            let Type::Pointer(ty) = self.p.types[self.f.locals[id.0].ty.0] else {
                                unreachable!()
                            };
                            if self.p.zero_sized(ty) {
                                "PV_NO_BYTES".into()
                            } else {
                                format!("&({member})")
                            }
                        } else {
                            member
                        };
                        self.line(format!("{} = {value};", self.local(*id)));
                    }
                    self.stmt(arm.body);
                    self.line("break;");
                    self.depth -= 1;
                }
                self.switches -= 1;
                if held.is_none() {
                    self.line("default: pv_abort(\"invalid enum tag\");");
                }
                self.depth -= 1;
                self.line("}");
                self.depth -= 1;
                self.line("}");
            }
            Stmt::Loop(id, body) => {
                // C11 6.8.5p6 permits assuming a side-effect-free loop
                // with a nonconstant controlling expression terminates.
                // Keep the IR's tests inside a constant-condition loop.
                self.line("while (true) {");
                self.depth += 1;
                self.loops.push(Loop {
                    id: *id,
                    switches: self.switches,
                    tail: last_statement(self.f, *body),
                    break_label: false,
                    continue_label: false,
                });
                self.stmt(*body);
                let frame = self.loops.pop().unwrap();
                if frame.continue_label {
                    self.line(format!("pv_continue{id}:;"));
                }
                self.depth -= 1;
                self.line("}");
                if frame.break_label {
                    self.line(format!("pv_break{id}:;"));
                }
            }
            Stmt::Break(id) => self.jump(*id, true),
            Stmt::Continue(target) => {
                let frame = self.loops.last().unwrap();
                if frame.id != *target || frame.tail != Some(id) {
                    self.jump(*target, false);
                }
            }
            Stmt::Return(o) => {
                if self.p.zero_sized(self.f.result) {
                    self.line("return;")
                } else {
                    self.line(format!("return {};", self.operand(o)))
                }
            }
            Stmt::Unreachable => self.line("PV_UNREACHABLE();"),
            Stmt::Abort => self.line("pv_abort(\"explicit abort\");"),
            Stmt::Asm(asm) => self.asm(asm),
            Stmt::Start(_) | Stmt::End(_) => (),
            Stmt::Assert(o) => self.line(format!(
                "if (!({})) pv_abort(\"assertion failed\");",
                self.operand(o)
            )),
            Stmt::Store(id, o) => {
                if !matches!(self.p.types[self.f.locals[id.0].ty.0], Type::Pointer(t) if self.p.zero_sized(t))
                {
                    self.write(&Place::local(*id).deref(), &self.operand(o))
                }
            }
            Stmt::Free(o) => self.line(format!("free({});", self.operand(o))),
            Stmt::Wait(at, old) => self.line(format!(
                "pv_wait({}, {});",
                self.operand(at),
                self.operand(old)
            )),
            Stmt::Wake { at, all } => self.line(format!(
                "pv_wake({}, {});",
                self.operand(at),
                u8::from(*all)
            )),
            Stmt::SlotRelease(mark) => self.line(format!("pv_slot_top = {};", self.operand(mark))),
            Stmt::CopyBytes(dst, src, n) => self.line(format!(
                "if (({2}) != 0) memcpy({0}, {1}, (size_t)({2}));",
                self.operand(dst),
                self.operand(src),
                self.operand(n)
            )),
            Stmt::MoveBytes(dst, src, n) => self.line(format!(
                "if (({2}) != 0) memmove({0}, {1}, (size_t)({2}));",
                self.operand(dst),
                self.operand(src),
                self.operand(n)
            )),
            Stmt::Fence(order) => {
                self.line(format!("__atomic_thread_fence({});", c_write_order(*order)));
            }
            Stmt::Atomic {
                op,
                order,
                old,
                at,
                value,
            } => self.atomic(*op, *order, old.as_ref(), at, value.as_ref()),
            Stmt::CompareExchange {
                order,
                failed,
                done,
                old,
                at,
                expected,
                new,
            } => {
                let (at, ty) = self.atomic_place(at);
                // the builtin wants no weaker order for the exchange itself
                let order = with_failure(*order, *failed);
                self.line("{");
                self.depth += 1;
                self.line(format!(
                    "{ty} pv_found = ({ty})({});",
                    self.operand(expected)
                ));
                self.line(format!(
                    "{} = __atomic_compare_exchange_n({at}, &pv_found, ({ty})({}), 0, {}, {});",
                    self.place(done),
                    self.operand(new),
                    c_order(order),
                    c_order(*failed),
                ));
                self.line(format!("{} = pv_found;", self.place(old)));
                let weak = |o| matches!(o, Order::Relaxed | Order::Release);
                if weak(order) || weak(*failed) {
                    self.line("PV_READ_FIRST(pv_found);");
                }
                self.depth -= 1;
                self.line("}");
            }
            Stmt::SetBytes(dst, b, n) => self.line(format!(
                "if (({2}) != 0) memset({0}, (int)({1}), (size_t)({2}));",
                self.operand(dst),
                self.operand(b),
                self.operand(n)
            )),
        }
    }
    fn fold_assignment(&mut self, s: StmtId) {
        let Stmt::Assign(place, v) = &self.f.statements[s.0] else {
            unreachable!()
        };
        let id = place.as_local().unwrap();
        let ty = self.f.locals[id.0].ty;
        let value = self.value(v);
        let expression = match self.p.types[ty.0] {
            // A C comparison has type int but already produces 0 or 1.
            Type::Bool if matches!(v, Value::Prim(op, ..) if op.is_comparison()) => value,
            Type::Array(..) | Type::Slice(_) if matches!(v, Value::Array(_) | Value::Range(..)) => {
                format!("(({}){value})", c_type(self.p, ty))
            }
            Type::Struct(_)
            | Type::Enum(_)
            | Type::Array(..)
            | Type::Slice(_)
            | Type::Integer { bits: 128, .. } => format!("({value})"),
            _ => format!("(({})({value}))", c_type(self.p, ty)),
        };
        self.folded = Some((id, expression));
    }

    fn block(&mut self, ss: &[StmtId]) {
        for &s in ss {
            if self.folds.next[s.0] {
                self.fold_assignment(s);
            } else {
                self.stmt(s);
                self.folded = None;
            }
        }
    }

    fn jump(&mut self, id: usize, breaks: bool) {
        let inner = self.loops.last().unwrap();
        if inner.id == id && (!breaks || inner.switches == self.switches) {
            self.line(if breaks { "break;" } else { "continue;" });
            return;
        }
        let target = self
            .loops
            .iter_mut()
            .rev()
            .find(|frame| frame.id == id)
            .unwrap();
        if breaks {
            target.break_label = true;
            self.line(format!("goto pv_break{id};"));
        } else {
            target.continue_label = true;
            self.line(format!("goto pv_continue{id};"));
        }
    }

    fn conditional(&mut self, head: &str, o: &Operand, yes: StmtId, no: StmtId) {
        let mut condition = self.operand(o);
        let (mut head, mut yes, mut no) = (head, yes, no);
        loop {
            // A folded comparison has parentheses of its own, and clang
            // rejects `if ((a == b))`.
            self.line(format!("{head} ({}) {{", unwrapped(&condition)));
            self.depth += 1;
            self.stmt(yes);
            self.depth -= 1;
            match self.branch(no) {
                Stmt::If(o, a, b) => {
                    head = "} else if";
                    condition = self.operand(o);
                    (yes, no) = (*a, *b);
                }
                Stmt::Block(ss) if ss.is_empty() => break,
                Stmt::Start(_) | Stmt::End(_) => break,
                _ => {
                    self.line("} else {");
                    self.depth += 1;
                    self.stmt(no);
                    self.depth -= 1;
                    break;
                }
            }
        }
        self.line("}");
    }

    fn branch(&self, mut id: StmtId) -> &Stmt {
        loop {
            match &self.f.statements[id.0] {
                Stmt::Block(ss) if ss.len() == 1 => id = ss[0],
                stmt => return stmt,
            }
        }
    }
}

/// The final statement of a straight-line block, ignoring erased lifetimes.
fn last_statement(f: &Function, id: StmtId) -> Option<StmtId> {
    match &f.statements[id.0] {
        Stmt::Block(ss) => ss.iter().rev().find_map(|&s| last_statement(f, s)),
        Stmt::Start(_) | Stmt::End(_) => None,
        _ => Some(id),
    }
}

/// `c` without the pair of parentheses around all of it, if it has one.
fn unwrapped(c: &str) -> &str {
    let Some(inner) = c.strip_prefix('(').and_then(|c| c.strip_suffix(')')) else {
        return c;
    };
    let mut depth = 0usize;
    for b in inner.bytes() {
        match b {
            b'(' => depth += 1,
            b')' if depth == 0 => return c,
            b')' => depth -= 1,
            _ => {}
        }
    }
    inner
}

/// The C compiler sees that `id` leaves the function on every path. A `switch`
/// never counts: where one is nested in another and every arm of both returns,
/// GCC at `-O0` with the address sanitizer still warns that control reaches
/// the end of the function.
fn exits_function(f: &Function, id: StmtId) -> bool {
    let Some(id) = last_statement(f, id) else {
        return false;
    };
    match &f.statements[id.0] {
        Stmt::Return(_) | Stmt::Abort | Stmt::Unreachable => true,
        Stmt::If(_, yes, no) => exits_function(f, *yes) && exits_function(f, *no),
        _ => false,
    }
}

/// The type and place of an argument the call takes from a local copy:
/// a structure read through a pointer.
///
/// GCC 12 and 13 compile `*out = f(*in)` wrongly. Where `f` returns a
/// pointer it found in its argument, their interprocedural analysis
/// decides that nothing behind `in` reaches `out`, and a later write
/// through that pointer is taken to change nothing. They read a copy
/// `t = *in; *out = f(t)` correctly, and it costs no instructions.
pub(super) fn copied_argument<'a>(
    p: &Program,
    f: &Function,
    borrowed: &[bool],
    a: &'a Arg,
) -> Option<(TypeId, &'a Place)> {
    let place = match a {
        Arg::Value(Operand::Read(p)) | Arg::Moved(p) => p,
        _ => return None,
    };
    let ty = p.place_ty(f, place);
    let structure = matches!(
        p.types[ty.0],
        Type::Struct(_) | Type::Enum(_) | Type::Array(..) | Type::Slice(_)
    );
    let pointer = place.path.contains(&Proj::Deref)
        || matches!(place.root, Root::Local(id) if borrowed[id.0]);
    (structure && pointer && !p.zero_sized(ty)).then_some((ty, place))
}

pub(super) fn function(
    p: &Program,
    layouts: &[Layout],
    id: usize,
    prefix: &str,
    readers: &[AtomicBool],
    stores: &AtomicBool,
) -> String {
    let f = &p.functions[id];
    let mut borrowed = vec![false; f.locals.len()];
    for p in &f.params {
        borrowed[p.local.0] = p.mode != Mode::Value;
    }
    let folds = fold::Folds::new(p, f, &borrowed);
    let mut e = Emit {
        p,
        layouts,
        f,
        out: String::new(),
        depth: 0,
        next: 0,
        borrowed,
        readers,
        stores,
        locals: names::locals(p, f),
        loops: Vec::new(),
        switches: 0,
        folds,
        folded: None,
    };
    e.line(format!(
        "{prefix}{} {{",
        prototype(p, f, &c_function(p, id), ParamNames::Source(&e.locals))
    ));
    e.depth = 1;
    for (id, local) in f.locals.iter().enumerate() {
        if e.folds.omitted[id] || p.zero_sized(local.ty) {
            continue;
        }
        let name = e.locals[id].clone();
        if !f.params.iter().any(|p| p.local.0 == id) {
            e.line(format!("{} {name} PV_UNUSED;", c_type(p, local.ty)));
        }
    }
    let body = f.body.unwrap();
    e.stmt(body);
    if !exits_function(f, body) {
        e.line("pv_abort(\"core function reached its end\");");
    }
    e.depth = 0;
    e.line("}");
    e.out
}

/// An order for the builtins of the C compiler (`backend_c::ATOMICS`).
fn c_order(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "PV_RELAXED",
        Order::Acquire => "__ATOMIC_ACQUIRE",
        Order::Release => "PV_RELEASE",
        Order::AcqRel => "__ATOMIC_ACQ_REL",
        Order::SeqCst => "__ATOMIC_SEQ_CST",
    }
}

/// The order of a store or a fence, which read nothing.
fn c_write_order(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "__ATOMIC_RELAXED",
        Order::Release => "__ATOMIC_RELEASE",
        _ => c_order(order),
    }
}

/// The order of an exchange that covers its order for the case where it only
/// loads: some C compilers refuse an exchange whose failure is the stronger.
fn with_failure(order: Order, failed: Order) -> Order {
    match (order, failed) {
        (_, Order::SeqCst) => Order::SeqCst,
        (Order::Relaxed, Order::Acquire) => Order::Acquire,
        (Order::Release, Order::Acquire) => Order::AcqRel,
        _ => order,
    }
}

fn mode_suffix(mode: Overflow) -> &'static str {
    match mode {
        Overflow::Checked => "",
        Overflow::Wrapping => "_w",
        Overflow::Proved => "_p",
        Overflow::Flag => "_o",
    }
}

/// An integer constant as a C expression; a constant expression below 128
/// bits.
pub(super) fn constant(o: &Operand) -> String {
    let Operand::Integer {
        bits,
        signed,
        value,
    } = *o
    else {
        unreachable!("an integer constant")
    };
    {
        if bits == 128 {
            let raw = value.bits();
            let high = (raw >> 64) as u64;
            let low = raw as u64;
            let tag = if signed { "i128" } else { "u128" };
            format!("pv_from_bits_{tag}(UINT64_C({high}), UINT64_C({low}))")
        } else if let IntegerValue::Signed(n) = value
            && n < 0
        {
            format!("(-INT{bits}_C({}) - INT{bits}_C(1))", -(n + 1))
        } else {
            format!("{}INT{bits}_C({value})", if signed { "" } else { "U" })
        }
    }
}

/// A part of the spare values of a type, as a constant.
pub(crate) fn spare_word(layouts: &[Layout], t: TypeId, part: Spare) -> String {
    format!("UINT64_C({})", layouts[t.0].spare(part))
}

pub(crate) fn enum_word(
    p: &proverb_erase::Program,
    layouts: &[Layout],
    t: TypeId,
    i: usize,
) -> String {
    let order = p.target.unwrap_or_default().endian;
    format!("UINT64_C({})", layouts[t.0].enum_word(i, order))
}

/// `SizeOf(t)` or `AlignOf(t)` as a `usize` of the program's target. A
/// zero-sized type has no C declaration; by the layout rule it has size 0
/// and alignment 1. `layout_assertions` checks the others against the rule
/// where the C compiler lays them out.
pub(crate) fn layout_word(p: &proverb_erase::Program, o: &Operand, t: TypeId) -> String {
    let bits = p.pointer_bits();
    if let Operand::OffsetOf(_, i) = *o {
        let Type::Struct(id) = p.types[t.0] else {
            unreachable!("verified struct offset")
        };
        let fields = &p.structs[id].fields;
        let at = |j| format!("offsetof({}, {})", c_type(p, t), field_name(p, id, j));
        // C omits empty fields. An empty instance has alignment one and
        // starts immediately after the last nonempty field.
        let value = if !p.zero_sized(fields[i].ty) {
            at(i)
        } else if let Some(j) = fields[..i].iter().rposition(|f| !p.zero_sized(f.ty)) {
            format!("{} + sizeof({})", at(j), c_type(p, fields[j].ty))
        } else {
            "0".to_string()
        };
        return format!("((uint{bits}_t)({value}))");
    }
    let size = matches!(o, Operand::SizeOf(_));
    if p.zero_sized(t) {
        format!("UINT{bits}_C({})", u8::from(!size))
    } else if size {
        format!("((uint{bits}_t)sizeof({}))", c_type(p, t))
    } else {
        format!("((uint{bits}_t)_Alignof({}))", c_type(p, t))
    }
}
