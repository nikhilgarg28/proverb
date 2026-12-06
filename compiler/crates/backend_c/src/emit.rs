use super::*;

struct Emit<'p> {
    p: &'p Program,
    f: &'p Function,
    out: String,
    depth: usize,
    next: usize,
    borrowed: Vec<bool>,
    breaks: Vec<bool>,
}
impl Emit<'_> {
    fn line(&mut self, s: impl AsRef<str>) {
        for _ in 0..self.depth {
            self.out.push_str("  ");
        }
        self.out.push_str(s.as_ref());
        self.out.push('\n');
    }
    fn local(&self, id: LocalId) -> String {
        if self.borrowed[id.0] {
            format!("(*pv_l{})", id.0)
        } else {
            format!("pv_l{}", id.0)
        }
    }
    fn index(&self, i: Index) -> String {
        match i {
            Index::Literal(n) => format!("UINT64_C({n})"),
            Index::Local(id) => self.local(id),
            Index::Deref(id) => self.place(Place::Deref(id)),
        }
    }
    fn place(&self, p: Place) -> String {
        match p {
            Place::Static(i) => format!("pv_static{i}"),
            Place::StaticElement(i, ix) => format!("pv_static{i}.data[{}]", self.index(ix)),
            Place::Local(id) => self.local(id),
            Place::Deref(id) => format!("(*({}))", self.local(id)),
            Place::Element(id, ix) => format!("{}.data[{}]", self.local(id), self.index(ix)),
            Place::DerefElement(id, ix) => {
                format!("{}.data[{}]", self.place(Place::Deref(id)), self.index(ix))
            }
            Place::Field(id, f) | Place::DerefField(id, f) => {
                let root = if matches!(p, Place::DerefField(..)) {
                    Place::Deref(id)
                } else {
                    Place::Local(id)
                };
                let Type::Struct(s) = self.p.types[self.operand_ty(Operand::Read(root)).0] else {
                    unreachable!()
                };
                format!("{}.{}", self.place(root), field_name(self.p, s, f))
            }
        }
    }
    fn operand(&self, o: Operand) -> String {
        match o {
            Operand::Read(p) => self.place(p),
            Operand::Function(id) => c_function(id),
            Operand::Integer {
                bits,
                signed,
                value,
            } => {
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
            Operand::U32(n) => format!("UINT32_C({n})"),
            Operand::Bool(b) => b.to_string(),
            Operand::Char(n) => format!("UINT32_C({n})"),
            Operand::Unit => "(void)0".into(),
        }
    }
    fn value(&self, v: &Value) -> String {
        match v {
            Value::Use(o) | Value::CharConversion(o) | Value::FloatBitConversion(o) => {
                self.operand(*o)
            }
            Value::ArrayRepeat(_) => unreachable!("repetition is emitted at its assignment"),
            Value::Array(os) => format!(
                "{{ .data = {{{}}} }}",
                os.iter()
                    .map(|o| self.operand(*o))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Value::Range(place, lo, hi) => {
                let root = self.operand_ty(Operand::Read(*place));
                let t = match self.p.types[root.0] {
                    Type::Array(t, _) | Type::Slice(t) => t,
                    _ => unreachable!(),
                };
                let lo = self.index(*lo);
                let hi = self.index(*hi);
                let address = if self.p.zero_sized(t) || self.p.zero_sized(root) {
                    "((void *)0)".into()
                } else {
                    let data = format!("({}).data", self.place(*place));
                    // Checked Core only lends immutable statics by shared reference.
                    let data = if matches!(place, Place::Static(_)) {
                        format!("(({} *){data})", c_type(t))
                    } else {
                        data
                    };
                    // An empty slice may carry a null data pointer.
                    format!("({lo} == 0 ? {data} : {data} + {lo})")
                };
                format!("{{ .data = {address}, .len = (uint32_t)({hi} - {lo}) }}")
            }
            Value::Len(p, bits) => match self.p.types[self.operand_ty(Operand::Read(*p)).0] {
                Type::Array(_, n) => format!("UINT{bits}_C({n})"),
                Type::Slice(_) => format!("((uint{bits}_t)({}).len)", self.place(*p)),
                _ => unreachable!(),
            },
            Value::CallPtr(o, args) => {
                let Type::FnPtr(params, _) = &self.p.types[self.operand_ty(*o).0] else {
                    unreachable!()
                };
                let args = args
                    .iter()
                    .zip(params)
                    .filter(|(_, (_, t))| !self.p.zero_sized(*t))
                    .map(|(a, _)| match a {
                        Arg::Value(o) => self.operand(*o),
                        Arg::Shared(p) | Arg::Mutable(p) => format!("&({})", self.place(*p)),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("({})({args})", self.operand(*o))
            }
            Value::Prim(op, a, b) => {
                let ty = &self.p.types[self.operand_ty(*a).0];
                let (a, b) = (self.operand(*a), self.operand(*b));
                if let Type::Integer { bits, signed } = ty
                    && (*bits == 128 || !matches!(op, Op::Eq | Op::Lt | Op::Ne))
                {
                    let op = match op {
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
                    };
                    return format!(
                        "pv_{op}_{}{bits}({a}, {b})",
                        if *signed { "i" } else { "u" }
                    );
                }
                match op {
                    Op::Add => format!("pv_add({a}, {b})"),
                    Op::Sub => format!("pv_sub({a}, {b})"),
                    Op::Mul => format!("pv_mul({a}, {b})"),
                    Op::Div
                    | Op::Mod
                    | Op::Shl
                    | Op::Shr
                    | Op::BitAnd
                    | Op::BitOr
                    | Op::BitXor
                    | Op::Eq
                    | Op::Lt
                    | Op::Ne => {
                        let op = match op {
                            Op::Div => "/",
                            Op::Mod => "%",
                            Op::Shl => "<<",
                            Op::Shr => ">>",
                            Op::BitAnd => "&",
                            Op::BitOr => "|",
                            Op::BitXor => "^",
                            Op::Eq => "==",
                            Op::Lt => "<",
                            Op::Ne => "!=",
                            _ => unreachable!(),
                        };
                        format!("({a} {op} {b})")
                    }
                }
            }
            Value::Call(id, args) => {
                let args = args
                    .iter()
                    .zip(&self.p.functions[*id].params)
                    .filter(|(_, a)| {
                        !self
                            .p
                            .zero_sized(self.p.functions[*id].locals[a.local.0].ty)
                    })
                    .map(|(a, _)| match a {
                        Arg::Value(o) => self.operand(*o),
                        Arg::Shared(p) | Arg::Mutable(p) => format!("&({})", self.place(*p)),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{}({args})", c_function(*id))
            }
            Value::Struct(id, fields) => {
                let fs = fields
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !self.p.zero_sized(self.p.structs[*id].fields[*i].ty))
                    .map(|(i, o)| format!(".{} = {}", field_name(self.p, *id, i), self.operand(*o)))
                    .collect::<Vec<_>>();
                format!(
                    "(pv_s{id}){{{}}}",
                    if fs.is_empty() {
                        "0".into()
                    } else {
                        fs.join(", ")
                    }
                )
            }
            Value::Enum(id, v, fields) => {
                if self.p.enums[*id].variants[*v]
                    .fields
                    .iter()
                    .all(|t| self.p.zero_sized(*t))
                {
                    format!("(pv_e{id}){{.tag = UINT32_C({v})}}")
                } else {
                    let fs = fields
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| {
                            !self.p.zero_sized(self.p.enums[*id].variants[*v].fields[*i])
                        })
                        .map(|(i, o)| format!(".f{i} = {}", self.operand(*o)))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("(pv_e{id}){{.tag = UINT32_C({v}), .payload.v{v} = {{{fs}}}}}")
                }
            }
            Value::Address(p) => {
                if self.p.zero_sized(self.operand_ty(Operand::Read(*p))) {
                    "((void *)0)".into()
                } else {
                    format!("&({})", self.place(*p))
                }
            }
            Value::Load(id) => format!("*({})", self.local(*id)),
            Value::PointerCast(o, t) => format!("(({})({}))", c_type(*t), self.operand(*o)),
        }
    }
    fn operand_ty(&self, o: Operand) -> TypeId {
        match o {
            Operand::Read(Place::Static(i)) => self.p.statics[i].ty,
            Operand::Read(Place::StaticElement(i, _)) => match self.p.types[self.p.statics[i].ty.0]
            {
                Type::Array(t, _) => t,
                _ => unreachable!(),
            },
            Operand::Read(Place::Local(id)) => self.f.locals[id.0].ty,
            Operand::Read(Place::Deref(id) | Place::Element(id, _)) => {
                match self.p.types[self.f.locals[id.0].ty.0] {
                    Type::Pointer(t) | Type::Array(t, _) | Type::Slice(t) => t,
                    _ => unreachable!(),
                }
            }
            Operand::Function(id) => {
                let f = &self.p.functions[id];
                TypeId(self.p.types.iter().position(|t| matches!(t, Type::FnPtr(ps,r) if *r == f.result && ps == &f.params.iter().map(|p| (p.mode,f.locals[p.local.0].ty)).collect::<Vec<_>>())).unwrap())
            }
            Operand::Read(Place::DerefElement(id, _)) => {
                match self.p.types[self.operand_ty(Operand::Read(Place::Deref(id))).0] {
                    Type::Array(t, _) | Type::Slice(t) => t,
                    _ => unreachable!(),
                }
            }
            Operand::Read(Place::Field(id, field) | Place::DerefField(id, field)) => {
                let root = if matches!(o, Operand::Read(Place::DerefField(..))) {
                    Place::Deref(id)
                } else {
                    Place::Local(id)
                };
                let Type::Struct(s) = self.p.types[self.operand_ty(Operand::Read(root)).0] else {
                    unreachable!()
                };
                self.p.structs[s].fields[field].ty
            }
            scalar => {
                let ty = match scalar {
                    Operand::U32(_) => Type::U32,
                    Operand::Integer { bits, signed, .. } => Type::Integer { bits, signed },
                    Operand::Bool(_) => Type::Bool,
                    Operand::Char(_) => Type::Char,
                    Operand::Unit => Type::Unit,
                    _ => unreachable!(),
                };
                TypeId(self.p.types.iter().position(|t| *t == ty).unwrap())
            }
        }
    }
    fn stmt(&mut self, id: StmtId) {
        let s = &self.f.statements[id.0];
        match s {
            Stmt::Block(ss) => {
                for s in ss {
                    self.stmt(*s);
                }
            }
            Stmt::Assign(p, v) => {
                if self.p.zero_sized(self.operand_ty(Operand::Read(*p))) {
                    if matches!(v, Value::Call(..) | Value::CallPtr(..)) {
                        self.line(format!("{};", self.value(v)));
                    }
                } else if let Value::ArrayRepeat(o) = v {
                    let Type::Array(t, n) = self.p.types[self.operand_ty(Operand::Read(*p)).0]
                    else {
                        unreachable!()
                    };
                    let dst = self.place(*p);
                    self.line("{");
                    self.depth += 1;
                    self.line(format!("{} pv_elem = {};", c_type(t), self.operand(*o)));
                    self.line(format!(
                        "for (uint32_t pv_i = 0; pv_i < UINT32_C({n}); ++pv_i) {dst}.data[pv_i] = pv_elem;"
                    ));
                    self.depth -= 1;
                    self.line("}");
                } else {
                    let value = if matches!(v, Value::Array(_) | Value::Range(..)) {
                        format!(
                            "({}){}",
                            c_type(self.operand_ty(Operand::Read(*p))),
                            self.value(v)
                        )
                    } else {
                        self.value(v)
                    };
                    self.line(format!("{} = {value};", self.place(*p)));
                }
            }
            Stmt::If(o, a, b) => {
                self.line(format!("if ({}) {{", self.operand(*o)));
                self.depth += 1;
                self.stmt(*a);
                self.depth -= 1;
                self.line("} else {");
                self.depth += 1;
                self.stmt(*b);
                self.depth -= 1;
                self.line("}");
            }
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseMove(_, arms)
            | Stmt::CaseShared(_, arms) => {
                let tmp = self.next;
                self.next += 1;
                self.line("{");
                self.depth += 1;
                let source = match s {
                    Stmt::Case(o, _) => {
                        self.line(format!(
                            "{} pv_case{tmp} = {};",
                            c_type(self.operand_ty(*o)),
                            self.operand(*o)
                        ));
                        format!("pv_case{tmp}")
                    }
                    Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                        format!("({})", self.place(*p))
                    }
                    _ => unreachable!(),
                };
                self.line(format!("switch ({source}.tag) {{"));
                self.depth += 1;
                for arm in arms {
                    self.line(format!("case {}:", arm.variant));
                    self.depth += 1;
                    for (field, id) in arm
                        .binds
                        .iter()
                        .enumerate()
                        .filter(|(_, id)| !self.p.zero_sized(self.f.locals[id.0].ty))
                    {
                        let member = format!("{source}.payload.v{}.f{field}", arm.variant);
                        let value = if matches!(s, Stmt::CaseShared(..)) {
                            let Type::Pointer(ty) = self.p.types[self.f.locals[id.0].ty.0] else {
                                unreachable!()
                            };
                            if self.p.zero_sized(ty) {
                                "((void *)0)".into()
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
                self.line("default: pv_abort(\"invalid enum tag\");");
                self.depth -= 1;
                self.line("}");
                self.depth -= 1;
                self.line("}");
            }
            Stmt::Loop(id, body) => {
                self.line(format!("pv_continue{id}:;"));
                self.stmt(*body);
                self.line(format!("goto pv_continue{id};"));
                if self.breaks.get(*id).copied().unwrap_or(false) {
                    self.line(format!("pv_break{id}:;"));
                }
            }
            Stmt::Break(id) => self.line(format!("goto pv_break{id};")),
            Stmt::Continue(id) => self.line(format!("goto pv_continue{id};")),
            Stmt::Return(o) => {
                if self.p.zero_sized(self.f.result) {
                    self.line("return;")
                } else {
                    self.line(format!("return {};", self.operand(*o)))
                }
            }
            Stmt::Unreachable => self.line("PV_UNREACHABLE();"),
            Stmt::Abort => self.line("pv_abort(\"explicit abort\");"),
            Stmt::End(_) => (),
            Stmt::Assert(o) => self.line(format!(
                "if (!({})) pv_abort(\"assertion failed\");",
                self.operand(*o)
            )),
            Stmt::Store(id, o) => {
                if !matches!(self.p.types[self.f.locals[id.0].ty.0], Type::Pointer(t) if self.p.zero_sized(t))
                {
                    self.line(format!("*({}) = {};", self.local(*id), self.operand(*o)))
                }
            }
        }
    }
}
pub(super) fn function(p: &Program, id: usize) -> String {
    let f = &p.functions[id];
    let mut borrowed = vec![false; f.locals.len()];
    for p in &f.params {
        borrowed[p.local.0] = p.mode != Mode::Value;
    }
    let mut breaks = Vec::new();
    for s in &f.statements {
        if let Stmt::Break(id) = s {
            breaks.resize(breaks.len().max(id + 1), false);
            breaks[*id] = true;
        }
    }
    let mut e = Emit {
        p,
        f,
        out: String::new(),
        depth: 0,
        next: 0,
        borrowed,
        breaks,
    };
    e.line(format!(
        "static inline {} {{",
        prototype(p, f, &c_function(id))
    ));
    e.depth = 1;
    for (id, local) in f.locals.iter().enumerate() {
        if p.zero_sized(local.ty) {
            continue;
        }
        if !f.params.iter().any(|p| p.local.0 == id) {
            e.line(format!("{} pv_l{id};", c_type(local.ty)));
        }
        // sizeof is a use without reading uninitialized storage.
        e.line(format!("(void)sizeof(pv_l{id});"));
    }
    e.stmt(f.body.unwrap());
    e.line("pv_abort(\"core function reached its end\");");
    e.depth = 0;
    e.line("}");
    e.out
}
