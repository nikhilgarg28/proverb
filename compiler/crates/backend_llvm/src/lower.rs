//! Mutable locals use entry-block storage; SSA temporaries hold scalars or
//! aggregate addresses. Structured exits become explicit terminators. LLVM may
//! promote eligible storage without weakening the checked runtime operations.
mod byte_map;
mod diffusion;
mod scan;
mod threshold;
mod window;
use super::tuning::{Rank, WIDTH};
use crate::abi::{Abi, Pass, scalar};
use crate::facts::{
    ArrayBound, IndexUse, NoWrap, defined_signed_division, direct_shift, repeat_byte,
    sign_bit_clear,
};
use proverb_codegen::optimize::{Fill, Step};
use proverb_codegen::{
    Binding, Prepared, Result,
    native_layout::{Layout, align},
};
use proverb_erase::*;
use std::collections::{BTreeMap, HashMap};
#[derive(Clone)]
struct Val {
    ty: TypeId,
    v: String,
}
#[derive(Clone, Copy)]
pub(crate) enum LoopPolicy {
    Default,
    Avx2,
    Avx512 { bytes: bool, vnni: bool, vbmi: bool },
    UnrollFills,
}

struct Lower<'a> {
    p: &'a Program,
    type_ids: &'a HashMap<&'a Type, TypeId>,
    layouts: &'a [Layout],
    f: &'a Function,
    code: &'a proverb_codegen::packed::Bytecode,
    abi: Abi,
    allocas: String,
    body: String,
    next: usize,
    locals: Vec<String>,
    function: usize,
    ranks: &'a BTreeMap<usize, Rank>,
    level: Option<u32>,
    expand: bool,
    strategy: &'a super::tuning::Strategy<'a>,
    loops: HashMap<usize, (String, String)>,
}
fn vector(words: &[u32]) -> String {
    format!(
        "<{}>",
        words
            .iter()
            .map(|x| format!("i32 {x}"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

impl Lower<'_> {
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
    fn stack(&mut self, t: TypeId) -> String {
        let size = self.layouts[t.0].size;
        if size == 0 {
            return "null".into();
        }
        let n = format!("%{}", self.id());
        // Hoist every temporary into the entry block, including loop-body
        // temporaries. Repeated execution must not grow the native stack.
        self.allocas.push_str(&format!(
            "  {n} = alloca [{} x i8], align 8\n",
            align(size, 8).unwrap()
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
                self.expr(format!("load {s}, ptr {p}, align 1"))
            } else {
                p.into()
            },
        }
    }
    fn store(&mut self, p: &str, v: &Val) {
        let size = self.layouts[v.ty.0].size;
        if size == 0 {
            return;
        }
        if let Some(s) = scalar(self.p, v.ty) {
            self.ins(format!("store {s} {}, ptr {p}, align 1", v.v));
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
    fn index(&mut self, i: Index, bound: Option<ArrayBound>, use_: IndexUse) -> String {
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
                let narrow = self.p.types[v.ty.0] == Type::U32;
                // The proof belongs to this evaluation. In particular an
                // assignment may call code that changes the index.
                if let Some(bound) = bound {
                    let ty = if narrow { "i32" } else { "i64" };
                    let valid = self.expr(format!("icmp ult {ty} {}, {}", v.v, bound.limit(use_)));
                    self.ins(format!("call void @llvm.assume(i1 {valid})"));
                }
                if narrow {
                    let flag = if bound.is_some() { " nneg" } else { "" };
                    self.expr(format!("zext{flag} i32 {} to i64", v.v))
                } else {
                    v.v
                }
            }
        }
    }
    fn array_bound(&self, ty: TypeId) -> Option<ArrayBound> {
        match self.p.types[ty.0] {
            Type::Array(elem, n) => ArrayBound::new(n, self.layouts[elem.0].size),
            _ => None,
        }
    }
    fn slice_len(&mut self, address: &str, bits: u32) -> String {
        let p = self.offset(address, 8);
        let len = self.expr(format!("load i32, ptr {p}, align 1"));
        if bits == 64 {
            self.expr(format!("zext i32 {len} to i64"))
        } else {
            len
        }
    }
    fn element(
        &mut self,
        base: &str,
        t: TypeId,
        ix: &str,
        bound: Option<ArrayBound>,
    ) -> (String, TypeId) {
        let (base, t) = match self.p.types[t.0] {
            Type::Array(t, _) => (base.into(), t),
            Type::Slice(t) => (self.expr(format!("load ptr, ptr {base}, align 1")), t),
            _ => unreachable!(),
        };
        let stride = self.layouts[t.0].size;
        if stride == 0 {
            return ("null".into(), t);
        }
        // Even a one-past endpoint scales to at most the array's byte size.
        let flags = ArrayBound::flags(bound).suffix();
        let offset = self.expr(format!("mul{flags} i64 {ix}, {stride}"));
        (
            self.expr(format!("getelementptr i8, ptr {base}, i64 {offset}")),
            t,
        )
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
                Proj::Element(i) => {
                    let bound = self.array_bound(ty);
                    let elem = self.p.project(ty, proj).unwrap();
                    if self.layouts[elem.0].size == 0 {
                        ("null".into(), elem)
                    } else {
                        let ix = self.index(i, bound, IndexUse::Element);
                        if matches!(self.p.types[ty.0], Type::Slice(_)) {
                            // Core checked this element against this slice. Use
                            // the same descriptor and index as the address below.
                            // No promise about aliasing, alignment or provenance.
                            let len = self.slice_len(&base, 32);
                            let wide = self.expr(format!("zext i32 {len} to i64"));
                            let valid = self.expr(format!("icmp ult i64 {ix}, {wide}"));
                            self.ins(format!("call void @llvm.assume(i1 {valid})"));
                            // The preceding bound implies ix fits in u32.
                            // Keep the relation available after LLVM narrows
                            // arithmetic (e.g. a remainder by the slice length).
                            let narrow = self.expr(format!("trunc nuw i64 {ix} to i32"));
                            let valid = self.expr(format!("icmp ult i32 {narrow}, {len}"));
                            self.ins(format!("call void @llvm.assume(i1 {valid})"));
                        }
                        self.element(&base, ty, &ix, bound)
                    }
                }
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
        let call = format!("call {} {name}({args})", abi.ret());
        let v = if abi.ret() == "void" {
            self.ins(call);
            out.unwrap_or_else(|| "null".into())
        } else {
            let returned = self.expr(call);
            if let Pass::Chunks(n) = abi.result {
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
            Pass::Stack(_) => unreachable!(),
        }
    }
    fn value(&mut self, site: StmtId, v: &Value, expected: TypeId) -> Val {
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
                let mask = self.expr(format!("sub i64 0, {align}"));
                let bump = self.expr(format!("add i64 {top}, {align}"));
                let bump = self.expr(format!("sub i64 {bump}, 1"));
                let at = self.expr(format!("and i64 {bump}, {mask}"));
                let bytes = proverb_erase::SLOT_STACK_BYTES;
                let big = self.expr(format!(
                    "icmp ugt i64 {align}, {}",
                    proverb_erase::SLOT_ALIGN
                ));
                let past = self.expr(format!("icmp ugt i64 {at}, {bytes}"));
                let room = self.expr(format!("sub i64 {bytes}, {at}"));
                let over = self.expr(format!("icmp ugt i64 {size}, {room}"));
                let bad = self.expr(format!("or i1 {big}, {past}"));
                let bad = self.expr(format!("or i1 {bad}, {over}"));
                let ok = self.expr(format!("xor i1 {bad}, true"));
                self.require(&ok, 14);
                let end = self.expr(format!("add i64 {at}, {size}"));
                self.ins(format!("store i64 {end}, ptr @pv_slot_top, align 8"));
                Val {
                    ty: expected,
                    v: self.expr(format!("getelementptr i8, ptr @pv_slot_base, i64 {at}")),
                }
            }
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
                let mut abi = Abi::function(self.p, self.layouts, *id, false);
                abi.stack_borrows(self.f, self.layouts, args);
                if self
                    .strategy
                    .byte_maps()
                    .iter()
                    .any(|map| map.callee == *id && map.sites.contains(&site))
                {
                    return self.call(
                        &format!("@pv_map{}_{id}", self.function),
                        &abi,
                        expected,
                        &values,
                    );
                }
                let mut suffix = String::new();
                if let Some(rank) = self.ranks.get(id) {
                    let level = if *id == self.function {
                        self.level.and_then(|n| rank.next(self.f, args, n))
                    } else {
                        rank.literal(args)
                    };
                    if let Some(n) = level {
                        suffix = format!(".rank{n}");
                        if self.expand && level == self.level {
                            suffix.push_str(".step");
                        }
                    }
                } else if self.expand && *id == self.function {
                    suffix.push_str(".step");
                }
                self.call(
                    &format!("@pv_f{id}{suffix}"),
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
                let dynamic_pair = matches!((a, b), (Operand::Read(_), Operand::Read(_)));
                let a = self.operand(a);
                let ty = scalar(self.p, a.ty).unwrap();
                let signed = matches!(self.p.types[a.ty.0], Type::Integer { signed: true, .. });
                let bits = match self.p.types[a.ty.0] {
                    Type::Integer { bits, .. } => bits,
                    _ => 32,
                };
                if let Some(count) = direct_shift(*op, *mode, bits, b) {
                    let inst = match (*op, signed) {
                        (Op::Shl, _) => "shl",
                        (_, true) => "ashr",
                        _ => "lshr",
                    };
                    let v = self.expr(format!("{inst} {ty} {}, {count}", a.v));
                    return Val { ty: expected, v };
                }
                let b = self.operand(b);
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
                            Overflow::Proved | Overflow::Wrapping => {
                                // nuw constrains the difference. Give other uses of
                                // these same snapshots the ordering, even if the
                                // difference becomes dead. Skip literal operands.
                                if dynamic_pair
                                    && *op == Op::Sub
                                    && !signed
                                    && *mode == Overflow::Proved
                                {
                                    let valid =
                                        self.expr(format!("icmp uge {ty} {}, {}", a.v, b.v));
                                    self.ins(format!("call void @llvm.assume(i1 {valid})"));
                                }
                                let flags = NoWrap::arithmetic(*mode, signed).suffix();
                                self.expr(format!("{inst}{flags} {ty} {}, {}", a.v, b.v))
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
                        if signed && defined_signed_division(*op, *mode) {
                            self.expr(format!("s{inst} {ty} {}, {}", a.v, b.v))
                        } else if signed {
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
                    Overflow::Proved | Overflow::Wrapping => {
                        let flags = NoWrap::arithmetic(*mode, true).suffix();
                        self.expr(format!("sub{flags} {ty} 0, {}", x.v))
                    }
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
                let nonnegative = sign_bit_clear(*mode, (fb, fs), (tb, ts));
                let v = if tb == fb {
                    if nonnegative {
                        let fits = self.expr(format!("icmp sge {from} {}, 0", x.v));
                        self.ins(format!("call void @llvm.assume(i1 {fits})"));
                    }
                    x.v.clone()
                } else if tb < fb {
                    let flags = NoWrap::trunc(*mode, fs, ts).suffix();
                    self.expr(format!("trunc{flags} {from} {} to {target}", x.v))
                } else {
                    let ext = if nonnegative {
                        "zext nneg"
                    } else if fs {
                        "sext"
                    } else {
                        "zext"
                    };
                    self.expr(format!("{ext} {from} {} to {target}", x.v))
                };
                let v = if matches!(mode, Overflow::Checked | Overflow::Flag) {
                    // Compare in a type wide enough for both ranges.
                    let wide = format!("i{}", fb.max(tb) + 1);
                    let ext = if nonnegative {
                        "zext nneg"
                    } else if fs {
                        "sext"
                    } else {
                        "zext"
                    };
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
                if let Value::Enum(e, tag, _) = v
                    && !self.p.enums[*e].untagged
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
                let size = self.layouts[expected.0].size;
                if size == 0 {
                    return Val {
                        ty: expected,
                        v: ptr,
                    };
                }
                let byte = if matches!(self.p.types[t.0], Type::Integer { bits: 8, .. }) {
                    Some(self.operand(o).v)
                } else {
                    repeat_byte(o).map(|b| b.to_string())
                };
                if let Some(byte) = byte {
                    self.ins(format!(
                        "call void @llvm.memset.p0.i64(ptr {ptr}, i8 {byte}, i64 {size}, i1 false)"
                    ));
                } else {
                    let elem = self.operand(o);
                    self.store(&ptr, &elem);
                    let mut filled = 1;
                    while filled < count {
                        let copy = filled.min(count - filled);
                        let dst = self.offset(&ptr, filled as u32 * stride);
                        // copy <= filled, so the source ends before the destination.
                        let size = copy as u32 * stride;
                        self.ins(format!(
                            "call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {ptr}, i64 {size}, i1 false)"
                        ));
                        filled += copy;
                    }
                }
                Val {
                    ty: expected,
                    v: ptr,
                }
            }
            Value::Range(place, lo, hi) => {
                let (ptr, ty) = self.place(place);
                let bound = self.array_bound(ty);
                let a = self.index(*lo, bound, IndexUse::Endpoint);
                let b = self.index(*hi, bound, IndexUse::Endpoint);
                // Core checked lo <= hi <= length on this evaluation. A
                // slice length is unsigned 32-bit, possibly above i32::MAX.
                let slice =
                    matches!(self.p.types[ty.0], Type::Slice(t) if self.layouts[t.0].size != 0);
                if slice {
                    let len = self.slice_len(&ptr, 64);
                    let valid = self.expr(format!("icmp ule i64 {b}, {len}"));
                    self.ins(format!("call void @llvm.assume(i1 {valid})"));
                }
                if (slice || bound.is_some())
                    && !matches!(lo, Index::Literal(0))
                    && !matches!((lo, hi), (Index::Literal(_), Index::Literal(_)))
                {
                    // hi fits u32. Give LLVM the strict comparison it needs
                    // to simplify remainder by the number of endpoints.
                    let limit = self.expr(format!("add nuw nsw i64 {b}, 1"));
                    let valid = self.expr(format!("icmp ult i64 {a}, {limit}"));
                    self.ins(format!("call void @llvm.assume(i1 {valid})"));
                }
                let (base, _) = self.element(&ptr, ty, &a, bound);
                let (sub, trunc) = if slice {
                    (NoWrap::Both, NoWrap::Unsigned)
                } else {
                    (ArrayBound::flags(bound), ArrayBound::flags(bound))
                };
                let n = self.expr(format!("sub{} i64 {b}, {a}", sub.suffix()));
                let n = self.expr(format!("trunc{} i64 {n} to i32", trunc.suffix()));
                let ptr = self.stack(expected);
                self.ins(format!("store ptr {base}, ptr {ptr}, align 8"));
                let len = self.offset(&ptr, 8);
                self.ins(format!("store i32 {n}, ptr {len}, align 4"));
                Val {
                    ty: expected,
                    v: ptr,
                }
            }
            Value::Len(p, bits) => {
                let (address, ty) = self.place(p);
                let v = match self.p.types[ty.0] {
                    Type::Array(_, n) => n.to_string(),
                    Type::Slice(_) => self.slice_len(&address, *bits),
                    _ => unreachable!(),
                };
                Val { ty: expected, v }
            }
        }
    }
    fn affine_start(&mut self, fill: &Fill, input: LocalId) -> (Vec<String>, Step) {
        let ty = format!("<{WIDTH} x i32>");
        let seed = self.expr(format!("load i32, ptr {}, align 1", self.locals[input.0]));
        let first = self.expr(format!("insertelement {ty} poison, i32 {seed}, i32 0"));
        let broadcast = self.expr(format!(
            "shufflevector {ty} {first}, {ty} poison, <{WIDTH} x i32> zeroinitializer"
        ));
        let (coeffs, jump) = fill.coefficients(WIDTH);
        let init = coeffs
            .iter()
            .map(|c| {
                let m = vector(&c.iter().map(|a| a.mul).collect::<Vec<_>>());
                let b = vector(&c.iter().map(|a| a.add).collect::<Vec<_>>());
                let product = self.expr(format!("mul {ty} {broadcast}, {m}"));
                self.expr(format!("add {ty} {product}, {b}"))
            })
            .collect::<Vec<_>>();
        (init, jump)
    }
    fn advance(&mut self, current: &str, new: &str, jump: Step) {
        let ty = format!("<{WIDTH} x i32>");
        let product = self.expr(format!(
            "mul {ty} {current}, {}",
            vector(&[jump.mul; WIDTH])
        ));
        self.ins(format!(
            "%{new} = add {ty} {product}, {}",
            vector(&[jump.add; WIDTH])
        ));
    }
    // Issue target-independent vector arithmetic. A nonzero starting
    // counter takes the unmodified loop, including the zero-trip case.
    fn affine(&mut self, fill: &Fill, dot: Option<LocalId>) {
        let ty = format!("<{WIDTH} x i32>");
        let pre = self.id();
        let body = self.id();
        let done = self.id();
        let join = self.id();
        let index = self.locals[fill.index.0].clone();
        let state = self.locals[fill.state.0].clone();
        // A standalone prefix must leave at least one scalar iteration
        // to restore every temporary, including the replaced element.
        let limit = if dot.is_some() {
            self.jump(&pre);
            fill.limit
        } else {
            let start = self.expr(format!("load i64, ptr {index}, align 1"));
            let zero = self.expr(format!("icmp eq i64 {start}, 0"));
            self.ins(format!("br i1 {zero}, label %{pre}, label %{join}"));
            (fill.limit - 1) / WIDTH as u64 * WIDTH as u64
        };
        self.label(&pre);
        let input = dot.unwrap_or(fill.state);
        let (init, jump) = self.affine_start(fill, input);
        self.jump(&body);
        self.label(&body);
        let next = self.id();
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{body}]"));
        let streams = init
            .iter()
            .map(|v| {
                let new = self.id();
                let current = self.expr(format!("phi {ty} [{v}, %{pre}], [%{new}, %{body}]"));
                (current, new)
            })
            .collect::<Vec<_>>();
        let accumulator = dot.map(|_| {
            let sum = self.id();
            let acc = self.expr(format!(
                "phi {ty} [zeroinitializer, %{pre}], [%{sum}, %{body}]"
            ));
            (sum, acc)
        });
        let mut pair = Vec::new();
        for ((array, shift), (current, new)) in fill.outputs.iter().zip(&streams) {
            let data = self.expr(format!("lshr {ty} {current}, {}", vector(&[*shift; WIDTH])));
            if dot.is_some() {
                pair.push(data);
            } else {
                let ptr = self.expr(format!(
                    "getelementptr i32, ptr {}, i64 {i}",
                    self.locals[array.0]
                ));
                self.ins(format!("store {ty} {data}, ptr {ptr}, align 1"));
            }
            self.advance(current, new, jump);
        }
        if let Some((sum, acc)) = &accumulator {
            let product = self.expr(format!("mul {ty} {}, {}", pair[0], pair[1]));
            self.ins(format!("%{sum} = add {ty} {product}, {acc}"));
        }
        self.ins(format!("%{next} = add i64 {i}, {WIDTH}"));
        let end = self.expr(format!("icmp eq i64 %{next}, {}", limit));
        self.ins(format!(
            "br i1 {end}, label %{done}, label %{body}, !llvm.loop !4"
        ));
        self.label(&done);
        if let Some((sum, _)) = accumulator {
            let result = self.expr(format!(
                "call i32 @llvm.vector.reduce.add.v64i32({ty} %{sum})"
            ));
            self.ins(format!("ret i32 {result}"));
            return;
        }
        let last = &streams.last().unwrap().0;
        let carry = self.expr(format!("extractelement {ty} {last}, i32 {}", WIDTH - 1));
        self.ins(format!("store i32 {carry}, ptr {state}, align 1"));
        self.ins(format!("store i64 {}, ptr {index}, align 1", limit));
        self.jump(&join);
        self.label(&join);
    }
    // Unsigned bytes fit signed i16. Each adjacent pair of products
    // sums to at most 130050, so pmaddwd is exact. The outer sum wraps.
    fn byte_product(&mut self, x: LocalId, y: LocalId, count: u64, vnni: bool) {
        let pre = self.id();
        let body = self.id();
        let done = self.id();
        let next = self.id();
        // Four independent accumulators for each block of 128 bytes.
        let sums = [(); 4].map(|_| self.id());
        self.jump(&pre);
        self.label(&pre);
        self.jump(&body);
        self.label(&body);
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{body}]"));
        let accumulators = sums.each_ref().map(|sum| {
            self.expr(format!(
                "phi <16 x i32> [zeroinitializer, %{pre}], [%{sum}, %{body}]"
            ))
        });
        if vnni {
            // Byte dot multiplies unsigned by signed. Flip the high bit
            // to represent y-128, then subtract the dot with -128 once
            // after the loop. All sums are modulo 2^32, never saturating.
            let bias = format!("<{}>", vec!["i32 -2139062144"; 16].join(", "));
            for lane in 0..2 {
                let index = self.expr(format!("add i64 {i}, {}", 64 * lane));
                let [a, b] = [x, y].map(|id| {
                    let ptr = self.expr(format!(
                        "getelementptr i8, ptr {}, i64 {index}",
                        self.locals[id.0]
                    ));
                    self.expr(format!("load <16 x i32>, ptr {ptr}, align 1"))
                });
                let shifted = self.expr(format!("xor <16 x i32> {b}, {bias}"));
                for (k, operand) in [(lane, &shifted), (lane + 2, &bias)] {
                    self.ins(format!("%{} = call <16 x i32> @llvm.x86.avx512.vpdpbusd.512(<16 x i32> {}, <16 x i32> {a}, <16 x i32> {operand})",sums[k],accumulators[k]));
                }
            }
        } else {
            for (lane, (sum, acc)) in sums.iter().zip(accumulators).enumerate() {
                let index = self.expr(format!("add i64 {i}, {}", 32 * lane));
                let [a, b] = [x, y].map(|id| {
                    let ptr = self.expr(format!(
                        "getelementptr i8, ptr {}, i64 {index}",
                        self.locals[id.0]
                    ));
                    let data = self.expr(format!("load <32 x i8>, ptr {ptr}, align 1"));
                    self.expr(format!("zext <32 x i8> {data} to <32 x i16>"))
                });
                let pair = self.expr(format!(
                    "call <16 x i32> @llvm.x86.avx512.pmaddw.d.512(<32 x i16> {a}, <32 x i16> {b})"
                ));
                self.ins(format!("%{sum} = add <16 x i32> {acc}, {pair}"));
            }
        }
        self.ins(format!("%{next} = add i64 {i}, 128"));
        let stop = self.expr(format!("icmp eq i64 %{next}, {count}"));
        self.ins(format!(
            "br i1 {stop}, label %{done}, label %{body}, !llvm.loop !4"
        ));
        self.label(&done);
        let [a, b, c, d] = sums;
        let ab = self.expr(format!("add <16 x i32> %{a}, %{b}"));
        let cd = self.expr(format!("add <16 x i32> %{c}, %{d}"));
        let combine = if vnni { "sub" } else { "add" };
        let sum = self.expr(format!("{combine} <16 x i32> {ab}, {cd}"));
        let total = self.expr(format!(
            "call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> {sum})"
        ));
        self.ins(format!("ret i32 {total}"));
    }
    fn sample_input(
        &mut self,
        input: proverb_codegen::optimize::Input,
        i: &str,
        width: usize,
        ramp: Option<String>,
    ) -> String {
        use proverb_codegen::optimize::Input;
        match input {
            Input::Bytes(a) | Input::Words(a) => {
                let item = if matches!(input, Input::Words(_)) {
                    "i32"
                } else {
                    "i8"
                };
                let ptr = self.expr(format!(
                    "getelementptr {item}, ptr {}, i64 {i}",
                    self.locals[a.0]
                ));
                self.expr(format!("load <{width} x {item}>, ptr {ptr}, align 1"))
            }
            Input::Ramp(_) => ramp.expect("strided producer"),
        }
    }
    fn sample(
        &mut self,
        sample: proverb_codegen::optimize::Sample,
        i: &str,
        width: usize,
        ramp: Option<String>,
    ) -> String {
        let splat = |k| format!("<{}>", vec![format!("i32 {k}"); width].join(", "));
        let ty = format!("<{width} x i32>");
        let src = self.sample_input(sample.input, i, width, ramp);
        if let Some(projection) = sample.projection {
            use proverb_codegen::optimize::Projection;
            let (op, k) = match projection {
                Projection::ShiftRight(k) => ("lshr", k),
                Projection::Mask(k) => ("and", k),
            };
            self.expr(format!("{op} {ty} {src}, {}", splat(k)))
        } else {
            src
        }
    }
    // T(i + width) = T(i) + width * stride modulo 2^32.
    fn ramp_start(&mut self, a: LocalId, width: usize) -> (String, String) {
        let ty = format!("<{width} x i32>");
        let n = self.expr(format!("load i32, ptr {}, align 1", self.locals[a.0]));
        let lane = self.expr(format!("insertelement {ty} poison, i32 {n}, i32 0"));
        let stride = self.expr(format!(
            "shufflevector {ty} {lane}, {ty} poison, {ty} zeroinitializer"
        ));
        let offsets = (0..width)
            .map(|j| format!("i32 {j}"))
            .collect::<Vec<_>>()
            .join(", ");
        let initial = self.expr(format!("mul {ty} {stride}, <{offsets}>"));
        let scale = vec![format!("i32 {width}"); width].join(", ");
        let delta = self.expr(format!("mul {ty} {stride}, <{scale}>"));

        (initial, delta)
    }
    // Byte-valued words have three zero bytes, so the extra differences
    // contribute zero. Sum in i64 then project back to the wrapping u32.
    fn sad(&mut self, plan: &proverb_codegen::optimize::Sad) {
        let width = if plan.left.projection.is_none() {
            64
        } else {
            16
        };
        let ty = if width == 64 {
            "<64 x i8>"
        } else {
            "<16 x i32>"
        };
        let pre = self.id();
        let body = self.id();
        let done = self.id();
        self.jump(&pre);
        self.label(&pre);
        let ramp = if let proverb_codegen::optimize::Input::Ramp(a) = plan.left.input {
            Some(self.ramp_start(a, width))
        } else {
            None
        };
        // For neighboring samples the first pair is (x[0],x[0]).
        let initial = plan.right.is_none().then(|| {
            if ramp.is_some() {
                return "zeroinitializer".to_owned();
            }
            let first = self.sample(plan.left, "0", width, None);
            self.expr(format!(
                "shufflevector {ty} {first}, {ty} poison, <{width} x i32> zeroinitializer"
            ))
        });
        self.jump(&body);
        self.label(&body);
        let next = self.id();
        let sum = self.id();
        let current = self.id();
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{body}]"));
        let acc = self.expr(format!(
            "phi <8 x i64> [zeroinitializer, %{pre}], [%{sum}, %{body}]"
        ));
        let prev =
            initial.map(|v| self.expr(format!("phi {ty} [{v}, %{pre}], [%{current}, %{body}]")));
        let stream = ramp.map(|(initial, delta)| {
            let advance = self.id();
            let x = self.expr(format!(
                "phi {ty} [{initial}, %{pre}], [%{advance}, %{body}]"
            ));
            self.ins(format!("%{advance} = add {ty} {x}, {delta}"));
            x
        });
        let a = self.sample(plan.left, &i, width, stream);
        let b = if let Some(sample) = plan.right {
            self.sample(sample, &i, width, None)
        } else {
            self.ins(format!("%{current} = or {ty} {a}, zeroinitializer"));
            let mask = (width - 1..2 * width - 1)
                .map(|j| format!("i32 {j}"))
                .collect::<Vec<_>>()
                .join(", ");
            self.expr(format!(
                "shufflevector {ty} {}, {ty} {a}, <{width} x i32> <{mask}>",
                prev.unwrap()
            ))
        };
        let [a, b] = [a, b].map(|x| {
            if width == 64 {
                x
            } else {
                self.expr(format!("bitcast {ty} {x} to <64 x i8>"))
            }
        });
        let partial = self.expr(format!(
            "call <8 x i64> @llvm.x86.avx512.psad.bw.512(<64 x i8> {a}, <64 x i8> {b})"
        ));
        self.ins(format!("%{sum} = add <8 x i64> {acc}, {partial}"));
        self.ins(format!("%{next} = add i64 {i}, {width}"));
        let stop = self.expr(format!("icmp eq i64 %{next}, {}", plan.count));
        self.ins(format!(
            "br i1 {stop}, label %{done}, label %{body}, !llvm.loop !6"
        ));
        self.label(&done);
        let total = self.expr(format!(
            "call i64 @llvm.vector.reduce.add.v8i64(<8 x i64> %{sum})"
        ));
        let word = self.expr(format!("trunc i64 {total} to i32"));
        self.ins(format!("ret i32 {word}"));
    }
    /// Whether control can reach the statement after this subtree.
    fn stmt(&mut self, site: StmtId) -> bool {
        let stmt = self.code.read(site);
        match stmt {
            Stmt::SlotRelease(mark) => {
                let mark = self.operand(&mark).v;
                self.ins(format!("store i64 {mark}, ptr @pv_slot_top, align 8"));
            }
            Stmt::CopyBytes(dst, src, n) => {
                let dst = self.operand(&dst).v;
                let src = self.operand(&src).v;
                let n = self.operand(&n).v;
                // CopyBytes requires disjoint regions. LLVM permits null
                // pointers at zero length. MoveBytes below permits overlap.
                self.ins(format!(
                    "call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {src}, i64 {n}, i1 false)"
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
                let hint = match self.strategy.policy {
                    LoopPolicy::Avx512 { .. }
                        if super::tuning::strided_fill(self.p, self.code, &ss, |id| {
                            self.loops.contains_key(&id)
                        }) =>
                    {
                        Some(0)
                    }
                    LoopPolicy::UnrollFills
                        if super::tuning::affine_fill(self.p, self.f, self.code, &ss) =>
                    {
                        Some(2)
                    }
                    _ => None,
                };
                for s in ss {
                    if let Some(hint) = hint
                        && let Stmt::Continue(l) = self.code.read(s)
                    {
                        self.ins(format!(
                            "br label %{}, !llvm.loop !{hint}",
                            self.loops[&l].0
                        ));
                        return false;
                    }
                    if !self.stmt(s) {
                        return false;
                    }
                }
            }
            Stmt::Assign(p, v) => {
                // Type lookup must not load a destination index or assert
                // its bound before evaluating the right-hand side.
                let t = self.p.place_ty(self.f, &p);
                let v = self.value(site, &v, t);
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
            Stmt::Case(_, ref arms)
            | Stmt::CasePlace(_, ref arms)
            | Stmt::CaseMove(_, ref arms)
            | Stmt::CaseShared(_, ref arms) => {
                let (saved, ty) = match &stmt {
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
                let tag = self.expr(format!("load i32, ptr {saved}, align 4"));
                let join = self.id();
                let invalid = self.id();
                let blocks = arms.iter().map(|_| self.id()).collect::<Vec<_>>();
                if arms.len() == 2 {
                    // Verification requires distinct, exhaustive tags. Split
                    // validation from dispatch so an impossible arm can fold
                    // independently of the invalid-tag diagnostic.
                    let dispatch = self.id();
                    let valid = self.expr(format!("icmp ult i32 {tag}, 2"));
                    self.ins(format!(
                        "br i1 {valid}, label %{dispatch}, label %{invalid}"
                    ));
                    self.label(&dispatch);
                    let first = self.expr(format!("icmp eq i32 {tag}, {}", arms[0].variant));
                    self.ins(format!(
                        "br i1 {first}, label %{}, label %{}",
                        blocks[0], blocks[1]
                    ));
                } else {
                    let cases = arms
                        .iter()
                        .zip(&blocks)
                        .map(|(a, b)| format!("i32 {}, label %{b}", a.variant))
                        .collect::<Vec<_>>()
                        .join(" ");
                    self.ins(format!("switch i32 {tag}, label %{invalid} [ {cases} ]"));
                }
                self.label(&invalid);
                self.abort(6);
                let mut falls = false;
                for (a, b) in arms.iter().zip(&blocks) {
                    self.label(b);
                    for (i, l) in a.binds.iter().enumerate() {
                        let p = self.offset(&saved, self.layouts[ty.0].variants[a.variant][i]);
                        let field = self.f.locals[l.0].ty;
                        let v = if matches!(stmt, Stmt::CaseShared(..)) {
                            let Type::Pointer(t) = self.p.types[field.0] else {
                                unreachable!()
                            };
                            Val {
                                ty: field,
                                v: if self.layouts[t.0].size == 0 {
                                    "null".into()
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
                if let Some(map) = self.strategy.dense(site) {
                    self.dense_map(map);
                    return true;
                }
                if let Some(fill) = self.strategy.prefix(site) {
                    self.affine(fill, None);
                }
                let head = self.id();
                let exit = self.id();
                self.loops.insert(id, (head.clone(), exit.clone()));
                self.jump(&head);
                self.label(&head);
                if self.stmt(body) {
                    self.jump(&head);
                }
                self.loops.remove(&id);
                if !self.code.breaks().contains(&id) {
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
            Stmt::Return(o) | Stmt::ReturnBelow(o, _) => {
                let v = self.operand(&o);
                self.return_(v);
                return false;
            }
            Stmt::Unreachable => {
                self.ins("unreachable");
                return false;
            }
            Stmt::Abort => {
                self.abort(4);
                return false;
            }
            Stmt::Order {
                bits,
                left,
                strict,
                right,
            } => {
                // Local invariants remain available to shared folding. An
                // extra assume on a loop-carried slot can obstruct LLVM's
                // store combining (see perf/runtime/ORDERS.md). Restrict
                // residual export to relations over function inputs.
                if [left, right].iter().any(|v| {
                    matches!(v, Bound::Local(l) if !self.f.params.iter().any(|a| a.local == *l))
                }) {
                    return true;
                }
                let mut value = |term| match term {
                    Bound::Literal(n) => n.to_string(),
                    Bound::Local(l) => self.operand(&Operand::Read(Place::local(l))).v,
                };
                let a = value(left);
                let b = value(right);
                let op = if strict { "ult" } else { "ule" };
                let fact = self.expr(format!("icmp {op} i{bits} {a}, {b}"));
                self.ins(format!("call void @llvm.assume(i1 {fact})"));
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
                self.locals[a.local.0] = format!("%a{next}");
                // Preserve the readability of the eliminated complete scan.
                // A vectorizer can now safely look ahead on early exits.
                if a.mode == Mode::Shared
                    && let Some(bytes) = self.strategy.readable_bytes(a.local)
                {
                    self.ins(format!(
                        "call void @llvm.assume(i1 true) [ \"dereferenceable\"(ptr %a{next}, i64 {bytes}) ]"
                    ));
                }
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
                Pass::Chunks(n) => {
                    for i in 0..n {
                        let p = self.offset(&ptr, i as u32 * 8);
                        self.ins(format!("store i64 %a{}, ptr {p}, align 8", next + i));
                    }
                    next += n;
                }
                Pass::Void => unreachable!(),
            }
        }
    }
    fn finish(self, name: &str, linkage: &str) -> String {
        let range = self
            .code
            .result_limit()
            .map(|limit| format!("range(i32 0, {limit}) "))
            .unwrap_or_default();
        let params = self
            .abi
            .params()
            .iter()
            .enumerate()
            .map(|(i, t)| format!("{t} %a{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "define {linkage} {range}{} {name}({params}) \"frame-pointer\"=\"all\" {{\nentry:\n{}{}\n}}\n",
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
    id: usize,
    recursion: &super::tuning::Recursion,
    packed: &proverb_codegen::packed::Packed<'_>,
    strategy: super::tuning::Strategy<'_>,
    checked_executable: bool,
) -> Result<String> {
    let p = prepared.program();
    let ranks = &recursion.ranks;
    let recursive = recursion.bodies.get(&id);
    let f = if strategy.reduction.is_some() {
        &p.functions[id]
    } else {
        recursive.unwrap_or_else(|| packed.header())
    };
    if f.body.is_none() && !prepared.called().contains(&id) {
        return Ok(String::new());
    }
    let make = |foreign| Lower {
        p,
        type_ids,
        layouts,
        f,
        code: packed.code(),
        abi: {
            let mut abi = Abi::function(p, layouts, id, foreign);
            if checked_executable {
                abi.checked_borrows(p, &p.functions[id]);
            }
            abi
        },
        allocas: String::new(),
        body: String::new(),
        next: 0,
        locals: vec![],
        function: id,
        ranks,
        level: None,
        expand: false,
        strategy: &strategy,
        loops: HashMap::new(),
    };
    let mut l = make(false);
    l.setup();
    let mut expansion = String::new();
    if let Some(body) = f.body {
        let mut copy = |suffix: &str, level, expand| {
            let mut clone = make(false);
            clone.level = level;
            clone.expand = expand;
            clone.setup();
            if clone.stmt(body) {
                clone.abort(7);
            }
            expansion.push_str(&clone.finish(&format!("@pv_f{id}{suffix}"), "internal"));
        };
        if let Some(rank) = ranks.get(&id) {
            for n in 0..=rank.top {
                let expand = rank.expand && n > 0;
                copy(&format!(".rank{n}"), Some(n), expand);
                if expand {
                    copy(&format!(".rank{n}.step"), Some(n), false);
                }
            }
        } else if let Some(rec) = recursive
            && super::tuning::expand_siblings(p, layouts, id, rec)
        {
            copy(".step", None, false);
            l.expand = true;
        }
        for map in strategy.byte_maps() {
            let name = format!("pv_map{id}_{}", map.callee);
            let data = map
                .values
                .iter()
                .map(|n| format!("i8 {n}"))
                .collect::<Vec<_>>()
                .join(", ");
            // Preserve a cheap first half when the next address can
            // depend on this result. Avoid serial loads on that path.
            let fast = if map.values[..128].iter().all(|n| *n == map.values[0]) {
                format!(
                    "  %low = icmp ult i8 %b, 128\n  br i1 %low, label %hit, label %lookup\nhit:\n  ret i32 {}\nlookup:\n",
                    map.values[0]
                )
            } else {
                String::new()
            };
            // GEP sign-extends a byte index. Zero-extend first.
            expansion.push_str(&format!(
                "@{name}.data = private unnamed_addr constant [256 x i8] [{data}], align 64
define internal i32 @{name}(i8 %b) {{
{fast}  %slot = zext i8 %b to i32
  %p = getelementptr [256 x i8], ptr @{name}.data, i32 0, i32 %slot
  %byte = load i8, ptr %p, align 1
  %result = zext i8 %byte to i32
  ret i32 %result
}}
"
            ));
        }
        if let Some(table) = strategy.table() {
            // A final sentinel makes unsigned min a total, in-bounds index.
            let last = table.values.len();
            let ty = format!("[{} x i32]", last + 1);
            let data = table
                .values
                .iter()
                .chain([&table.fallback])
                .map(|n| format!("i32 {n}"))
                .collect::<Vec<_>>()
                .join(", ");
            expansion.push_str(&format!(
                "@pv_table{id} = private unnamed_addr constant {ty} [{data}], align 4\n"
            ));
            let inside = l.expr(format!("icmp ult i32 %a0, {last}"));
            let slot = l.expr(format!("select i1 {inside}, i32 %a0, i32 {last}"));
            let ptr = l.expr(format!(
                "getelementptr {ty}, ptr @pv_table{id}, i32 0, i32 {slot}"
            ));
            let result = l.expr(format!("load i32, ptr {ptr}, align 4"));
            l.ins(format!("ret i32 {result}"));
        } else if let Some(chosen) = strategy.reduction {
            use super::tuning::Chosen;
            match chosen {
                Chosen::Diffusion(d) => l.diffusion(d),
                Chosen::ByteProduct { x, y, count, vnni } => l.byte_product(x, y, count, vnni),
                Chosen::Threshold { source, op, count } => l.threshold(source, op, count),
                Chosen::Window {
                    source,
                    op,
                    count,
                    narrow,
                } => l.window(source, op, count, narrow),
                Chosen::Sad(plan) => l.sad(plan),
                Chosen::Dot { fill, seed } => l.affine(fill, Some(seed)),
            }
        } else if checked_executable
            && recursive.is_none()
            && let Some(scan) = strategy.scan()
        {
            l.scan(scan);
        } else if l.stmt(body) {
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
            Binding::External(s) => l.call(
                &format!("@{s}"),
                &Abi::function(p, layouts, id, true),
                f.result,
                &args,
            ),
        };
        l.return_(v);
    }
    let mut text = l.finish(&format!("@pv_f{id}"), "internal");
    text.push_str(&expansion);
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
