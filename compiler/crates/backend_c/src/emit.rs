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
    fn place(&self, p: Place) -> String {
        match p {
            Place::Local(id) => self.local(id),
            Place::Field(id, f) => {
                let Type::Struct(s) = self.p.types[self.f.locals[id.0].ty.0] else {
                    unreachable!()
                };
                format!("{}.{}", self.local(id), field_name(self.p, s, f))
            }
        }
    }
    fn operand(&self, o: Operand) -> String {
        match o {
            Operand::Read(p) => self.place(p),
            Operand::U32(n) => format!("UINT32_C({n})"),
            Operand::Bool(b) => b.to_string(),
            Operand::Unit => "(pv_unit){0}".into(),
        }
    }
    fn value(&self, v: &Value) -> String {
        match v {
            Value::Use(o) => self.operand(*o),
            Value::Prim(op, a, b) => {
                let (a, b) = (self.operand(*a), self.operand(*b));
                match op {
                    Op::Add => format!("pv_add({a}, {b})"),
                    Op::Sub => format!("pv_sub({a}, {b})"),
                    Op::Mul => format!("pv_mul({a}, {b})"),
                    Op::Div | Op::Eq | Op::Lt | Op::Ne => {
                        let op = match op {
                            Op::Div => "/",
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
                    .map(|a| match a {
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
                if fields.is_empty() {
                    format!("(pv_e{id}){{.tag = UINT32_C({v})}}")
                } else {
                    let fs = fields
                        .iter()
                        .map(|o| self.operand(*o))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("(pv_e{id}){{.tag = UINT32_C({v}), .payload.v{v} = {{{fs}}}}}")
                }
            }
            Value::Address(p) => format!("&({})", self.place(*p)),
            Value::Load(id) => format!("*({})", self.local(*id)),
        }
    }
    fn operand_ty(&self, o: Operand) -> TypeId {
        match o {
            Operand::Read(Place::Local(id)) => self.f.locals[id.0].ty,
            Operand::Read(Place::Field(id, field)) => {
                let Type::Struct(s) = self.p.types[self.f.locals[id.0].ty.0] else {
                    unreachable!()
                };
                self.p.structs[s].fields[field].ty
            }
            _ => unreachable!("case operand is an enum place"),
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
            Stmt::Assign(p, v) => self.line(format!("{} = {};", self.place(*p), self.value(v))),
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
            Stmt::Case(o, arms) => {
                let tmp = self.next;
                self.next += 1;
                self.line("{");
                self.depth += 1;
                self.line(format!(
                    "{} pv_case{tmp} = {};",
                    c_type(self.operand_ty(*o)),
                    self.operand(*o)
                ));
                self.line(format!("switch (pv_case{tmp}.tag) {{"));
                self.depth += 1;
                for arm in arms {
                    self.line(format!("case {}:", arm.variant));
                    self.depth += 1;
                    for (field, id) in arm.binds.iter().enumerate() {
                        self.line(format!(
                            "{} = pv_case{tmp}.payload.v{}.f{field};",
                            self.local(*id),
                            arm.variant
                        ));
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
            Stmt::Return(o) => self.line(format!("return {};", self.operand(*o))),
            Stmt::Abort => self.line("pv_abort(\"explicit abort\");"),
            Stmt::End(_) => (),
            Stmt::Assert(o) => self.line(format!(
                "if (!({})) pv_abort(\"assertion failed\");",
                self.operand(*o)
            )),
            Stmt::Store(id, o) => {
                self.line(format!("*({}) = {};", self.local(*id), self.operand(*o)))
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
        prototype(f, &c_function(id))
    ));
    e.depth = 1;
    for (id, local) in f.locals.iter().enumerate() {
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
