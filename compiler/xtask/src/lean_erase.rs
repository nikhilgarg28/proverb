//! `cargo xtask lean-compare erase`: the compiler's erasure of chapter 13
//! Core against the Lean model of it (`lean/Proverb/CoreSpec/Erase.lean`).
//!
//! The model's `core-erase` erases every accepted program of
//! `litmus-chapter13/` and prints it in the canonical form that file
//! describes: the runtime IR as trees, types and functions by name, a place
//! as a local and a path. The compiler's IR is put in the same form here and
//! the two compared as JSON values. Even identical errors mean an accepted
//! program never got IR, and fail the gate.

use crate::chapter13_corpus::Model;
use proverb_erase::chapter13::Specialization;
use proverb_erase::{
    Arg, AsmMemory, Index, Op, Operand, Overflow, Place, Program, Proj, Root, Stmt, StmtId, Type,
    TypeId, Value,
};
use serde_json::{Value as J, json};
use std::collections::BTreeMap;
#[cfg(test)]
use std::fs;
use std::path::Path;

fn tagged(k: &str, v: J) -> J {
    json!({ k: v })
}

struct Canon<'a> {
    p: &'a Program,
}

impl Canon<'_> {
    fn ty(&self, t: TypeId) -> J {
        match &self.p.types[t.0] {
            Type::U32 => json!("u32"),
            Type::Integer { bits, signed } => tagged("int", json!([bits, signed])),
            Type::Bool => json!("bool"),
            Type::Char => json!("char"),
            Type::Float(w) => tagged("float", json!(w)),
            Type::Unit => json!("unit"),
            Type::Pointer(t) => tagged("ptr", self.ty(*t)),
            Type::Struct(s) => tagged("struct", json!(self.p.structs[*s].name)),
            Type::Enum(e) => tagged("enum", json!(self.p.enums[*e].name)),
            Type::Array(t, n) => tagged("array", json!([self.ty(*t), n])),
            Type::Slice(t) => tagged("slice", self.ty(*t)),
            Type::ForeignFn => json!("foreignFn"),
            Type::FnPtr(ps, r) => tagged(
                "fnPtr",
                json!([
                    ps.iter()
                        .map(|(m, t)| json!([mode(*m), self.ty(*t)]))
                        .collect::<Vec<_>>(),
                    self.ty(*r)
                ]),
            ),
        }
    }

    fn op(op: Op) -> &'static str {
        match op {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            Op::Div => "div",
            Op::Mod => "mod",
            Op::Shl => "shl",
            Op::Shr => "shr",
            Op::BitAnd => "and",
            Op::BitOr => "or",
            Op::BitXor => "xor",
            Op::Eq => "eq",
            Op::Ne => "ne",
            Op::Lt => "lt",
            Op::Le => "le",
            Op::Gt => "gt",
            Op::Ge => "ge",
        }
    }

    fn mode(mode: Overflow) -> &'static str {
        match mode {
            Overflow::Checked => "checked",
            Overflow::Proved => "proved",
            Overflow::Wrapping => "wrapping",
            Overflow::Flag => "flag",
        }
    }

    fn index(i: Index) -> J {
        match i {
            Index::Local(l) => tagged("local", json!(l.0)),
            Index::Deref(l) => tagged("deref", json!(l.0)),
            Index::Literal(n) => tagged("literal", json!(n)),
        }
    }

    fn place(&self, p: &Place) -> Result<J, String> {
        let (key, root) = match p.root {
            Root::Local(l) => ("root", json!(l.0)),
            Root::Static(s) => ("static", json!(self.p.statics[s].name)),
        };
        let path = p
            .path
            .iter()
            .map(|proj| match *proj {
                Proj::Deref => json!("deref"),
                Proj::Field(f) => tagged("field", json!(f)),
                Proj::Element(i) => tagged("element", Self::index(i)),
                Proj::Payload { variant, field } => tagged("payload", json!([variant, field])),
                Proj::Tag => unreachable!("no body reads a tag as a place"),
            })
            .collect::<Vec<_>>();
        Ok(json!({ key: root, "path": path }))
    }

    fn operand(&self, o: &Operand) -> Result<J, String> {
        Ok(match *o {
            Operand::Read(ref p) => tagged("read", self.place(p)?),
            Operand::Function(f) => tagged("function", json!(self.p.functions[f].name)),
            Operand::ForeignFn(f) => tagged("foreignFn", json!(self.p.functions[f].name)),
            Operand::Address(s) => tagged("address", json!(self.p.statics[s].name)),
            Operand::U32(n) => tagged("u32", json!(n)),
            Operand::Integer {
                bits,
                signed,
                value,
            } => tagged("integer", json!([bits, signed, value.to_string()])),
            Operand::Bool(b) => tagged("bool", json!(b)),
            Operand::Char(c) => tagged("char", json!(c)),
            Operand::Unit => json!("unit"),
            Operand::SizeOf(t) => tagged("sizeOf", self.ty(t)),
            Operand::AlignOf(t) => tagged("alignOf", self.ty(t)),
            Operand::OffsetOf(t, i) => tagged("offsetOf", json!([self.ty(t), i])),
            Operand::EnumOf(t, i) => tagged("enumOf", json!([self.ty(t), i])),
            Operand::SpareOf(t, part) => tagged(
                "spareOf",
                json!([self.ty(t), format!("{part:?}").to_lowercase()]),
            ),
        })
    }

    fn args(&self, args: &[Arg]) -> Result<J, String> {
        args.iter()
            .map(|a| {
                Ok(match a {
                    Arg::Value(o) => tagged("value", self.operand(o)?),
                    Arg::Moved(p) => tagged("moved", self.place(p)?),
                    Arg::Shared(p) => tagged("shared", self.place(p)?),
                    Arg::Mutable(p) => tagged("mutable", self.place(p)?),
                })
            })
            .collect::<Result<Vec<_>, String>>()
            .map(J::from)
    }

    fn operands(&self, os: &[Operand]) -> Result<J, String> {
        os.iter()
            .map(|o| self.operand(o))
            .collect::<Result<Vec<_>, String>>()
            .map(J::from)
    }

    fn value(&self, v: &Value) -> Result<J, String> {
        Ok(match v {
            Value::Use(o) => tagged("use", self.operand(o)?),
            Value::Call(f, args) => {
                tagged("call", json!([self.p.functions[*f].name, self.args(args)?]))
            }
            Value::CallPtr(o, args) => {
                tagged("callPtr", json!([self.operand(o)?, self.args(args)?]))
            }
            Value::Struct(s, os) => tagged(
                "struct",
                json!([self.p.structs[*s].name, self.operands(os)?]),
            ),
            Value::Enum(e, v, os) => tagged(
                "enum",
                json!([self.p.enums[*e].name, v, self.operands(os)?]),
            ),
            Value::Address(p) => tagged("address", self.place(p)?),
            Value::SliceData(p) => tagged("sliceData", self.place(p)?),
            Value::Array(os) => tagged("array", self.operands(os)?),
            Value::ArrayRepeat(o) => tagged("arrayRepeat", self.operand(o)?),
            Value::Range(p, lo, hi) => tagged(
                "range",
                json!([self.place(p)?, Self::index(*lo), Self::index(*hi)]),
            ),
            Value::Len(p, bits) => tagged("len", json!([self.place(p)?, bits])),
            Value::Prim(op, mode, a, b) => tagged(
                "prim",
                json!([
                    Self::op(*op),
                    Self::mode(*mode),
                    self.operand(a)?,
                    self.operand(b)?
                ]),
            ),
            Value::FloatBitConversion(o) => tagged("floatBits", self.operand(o)?),
            Value::CharConversion(o) => tagged("charConversion", self.operand(o)?),
            Value::Not(o) => tagged("not", self.operand(o)?),
            Value::Count(op, o) => {
                let op = match op {
                    proverb_erase::CountOp::Ones => "ones",
                    proverb_erase::CountOp::LeadingZeros => "leadingZeros",
                    proverb_erase::CountOp::TrailingZeros => "trailingZeros",
                };
                tagged("count", json!([op, self.operand(o)?]))
            }
            Value::Neg(mode, o) => tagged("neg", json!([Self::mode(*mode), self.operand(o)?])),
            Value::Convert(mode, o, t) => tagged(
                "convert",
                json!([Self::mode(*mode), self.operand(o)?, self.ty(*t)]),
            ),
            Value::Offset(a, b) => tagged("offset", json!([self.operand(a)?, self.operand(b)?])),
            Value::Slot(a, b) => tagged("slot", json!([self.operand(a)?, self.operand(b)?])),
            Value::SlotMark => json!("slotMark"),
            Value::IsNull(o) => tagged("isNull", self.operand(o)?),
            Value::PointerAddress(o) => tagged("pointerAddress", self.operand(o)?),
            Value::AddressPointer(o) => tagged("addressPointer", self.operand(o)?),
            Value::NullPtr => json!("nullPtr"),
            Value::PointerTag(p, n) => {
                tagged("pointerTag", json!([self.operand(p)?, self.operand(n)?]))
            }
            Value::PointerClear(p, m) => {
                tagged("pointerClear", json!([self.operand(p)?, self.operand(m)?]))
            }
            Value::PointerCast(o, t) => {
                tagged("pointerCast", json!([self.operand(o)?, self.ty(*t)]))
            }
            other => return Err(format!("{other:?} has no canonical form")),
        })
    }

    fn stmt(&self, f: &proverb_erase::Function, s: StmtId) -> Result<J, String> {
        Ok(match &f.statements[s.0] {
            Stmt::Block(ss) => tagged(
                "block",
                ss.iter()
                    .map(|s| self.stmt(f, *s))
                    .collect::<Result<Vec<_>, _>>()?
                    .into(),
            ),
            Stmt::Assign(p, v) => tagged("assign", json!([self.place(p)?, self.value(v)?])),
            Stmt::If(o, a, b) => tagged(
                "if",
                json!([self.operand(o)?, self.stmt(f, *a)?, self.stmt(f, *b)?]),
            ),
            Stmt::Case(o, arms) => {
                let arms = arms
                    .iter()
                    .map(|a| {
                        Ok(json!([
                            a.variant,
                            a.binds.iter().map(|l| l.0).collect::<Vec<_>>(),
                            self.stmt(f, a.body)?
                        ]))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                tagged("case", json!([self.operand(o)?, arms]))
            }
            Stmt::CasePlace(p, arms) => {
                let arms = arms
                    .iter()
                    .map(|a| Ok(json!([a.variant, self.stmt(f, a.body)?])))
                    .collect::<Result<Vec<_>, String>>()?;
                tagged("casePlace", json!([self.place(p)?, arms]))
            }
            Stmt::Loop(l, b) => tagged("loop", json!([l, self.stmt(f, *b)?])),
            Stmt::Break(l) => tagged("break", json!(l)),
            Stmt::Continue(l) => tagged("continue", json!(l)),
            Stmt::Return(o) => tagged("return", self.operand(o)?),
            Stmt::Unreachable => json!("unreachable"),
            Stmt::Abort => json!("abort"),
            Stmt::Asm(asm) => {
                let place = |p: &Option<Place>| p.as_ref().map_or(Ok(J::Null), |p| self.place(p));
                let registers = asm
                    .registers
                    .iter()
                    .map(|r| {
                        Ok(json!([
                            r.name,
                            place(&r.input)?,
                            place(&r.output)?,
                            r.changed
                        ]))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                let memory = asm
                    .memory
                    .iter()
                    .map(|m| {
                        Ok(match m {
                            AsmMemory::Place {
                                place,
                                written,
                                home,
                            } => tagged("place", json!([self.place(place)?, written, home])),
                            AsmMemory::Address { text, ty } => {
                                tagged("address", json!([text, self.ty(*ty)]))
                            }
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                tagged("asm", json!([asm.arch, asm.lines, registers, memory]))
            }
            Stmt::Start(l) => tagged("start", json!(l.0)),
            Stmt::End(l) => tagged("end", json!(l.0)),
            Stmt::SlotRelease(o) => tagged("slotRelease", self.operand(o)?),
            Stmt::CopyBytes(a, b, n) => tagged(
                "copyBytes",
                json!([self.operand(a)?, self.operand(b)?, self.operand(n)?]),
            ),
            Stmt::MoveBytes(a, b, n) => tagged(
                "moveBytes",
                json!([self.operand(a)?, self.operand(b)?, self.operand(n)?]),
            ),
            Stmt::SetBytes(a, b, n) => tagged(
                "setBytes",
                json!([self.operand(a)?, self.operand(b)?, self.operand(n)?]),
            ),
            Stmt::Atomic {
                op,
                order,
                old,
                at,
                value,
            } => tagged(
                "atomic",
                json!([
                    op,
                    order,
                    old.as_ref().map(|p| self.place(p)).transpose()?,
                    self.place(at)?,
                    value.as_ref().map(|o| self.operand(o)).transpose()?
                ]),
            ),
            Stmt::CompareExchange {
                order,
                failed,
                done,
                old,
                at,
                expected,
                new,
            } => tagged(
                "compareExchange",
                json!([
                    order,
                    failed,
                    self.place(done)?,
                    self.place(old)?,
                    self.place(at)?,
                    self.operand(expected)?,
                    self.operand(new)?
                ]),
            ),
            Stmt::Fence(order) => tagged("fence", json!(order)),
            other => return Err(format!("{other:?} has no canonical form")),
        })
    }

    fn program(&self) -> Result<J, String> {
        let statics = self
            .p
            .statics
            .iter()
            .map(|s| {
                Ok(json!([
                    s.name,
                    self.ty(s.ty),
                    self.operands(&s.init)?,
                    s.variants
                ]))
            })
            .collect::<Result<Vec<J>, String>>()?;
        let structs: BTreeMap<&str, J> = self
            .p
            .structs
            .iter()
            .map(|s| {
                let fields: Vec<J> = s
                    .fields
                    .iter()
                    .map(|f| json!([f.name, self.ty(f.ty)]))
                    .collect();
                (s.name.as_str(), json!([s.name, fields]))
            })
            .collect();
        let enums: BTreeMap<&str, J> = self
            .p
            .enums
            .iter()
            .map(|e| {
                let vs: Vec<J> = e
                    .variants
                    .iter()
                    .map(|v| {
                        json!([
                            v.name,
                            v.fields.iter().map(|t| self.ty(*t)).collect::<Vec<_>>()
                        ])
                    })
                    .collect();
                (e.name.as_str(), json!([e.name, vs]))
            })
            .collect();
        let mut functions = BTreeMap::new();
        for f in &self.p.functions {
            let body = match f.body {
                Some(b) => self.stmt(f, b)?,
                None => J::Null,
            };
            functions.insert(
                f.name.as_str(),
                json!({
                    "name": f.name,
                    "cAbi": matches!(f.linkage, proverb_erase::Linkage::C | proverb_erase::Linkage::Through),
                    "through": f.linkage == proverb_erase::Linkage::Through,
                    "params": f.params.iter().map(param).collect::<Vec<_>>(),
                    "result": self.ty(f.result),
                    "locals": f.locals.iter().map(|l| json!([l.name, self.ty(l.ty)])).collect::<Vec<_>>(),
                    "body": body,
                }),
            );
        }
        // the unions, which store no tag, by name
        let mut untagged: Vec<&str> = self
            .p
            .enums
            .iter()
            .filter(|e| e.untagged)
            .map(|e| e.name.as_str())
            .collect();
        untagged.sort_unstable();
        // the integers that store the declared tags, by the name of the enum
        let mut tags: Vec<(&str, J)> = (self.p.enums.iter())
            .filter_map(|e| Some((e.name.as_str(), self.ty(e.tag?))))
            .collect();
        let mut tag_values: Vec<_> = self
            .p
            .enums
            .iter()
            .filter(|e| e.tag.is_some())
            .map(|e| (&e.name, &e.tag_values))
            .collect();
        tag_values.sort_unstable_by_key(|(name, _)| *name);
        tags.sort_unstable_by_key(|(name, _)| *name);
        // the variants with a field of a type without values, by the name of the enum
        let mut never: Vec<(&str, Vec<usize>)> = (self.p.enums.iter())
            .map(|e| {
                let variants = e.variants.iter().enumerate();
                let never = variants.filter(|(_, v)| v.never).map(|(i, _)| i);
                (e.name.as_str(), never.collect())
            })
            .filter(|(_, never): &(_, Vec<_>)| !never.is_empty())
            .collect();
        never.sort_unstable();
        // the declared alignments, by the name of the struct
        let mut aligned: Vec<(&str, u64)> = (self.p.structs.iter())
            .filter_map(|s| Some((s.name.as_str(), s.align?)))
            .collect();
        aligned.sort_unstable();
        // the structs whose bytes change behind a `&`, by name
        let mut shared: Vec<&str> = (self.p.structs.iter())
            .filter(|s| s.shared_writes)
            .map(|s| s.name.as_str())
            .collect();
        shared.sort_unstable();
        // the fields whose numbers a proof bounds, by the name of the struct
        let mut numbers: Vec<(&str, J)> = (self.p.structs.iter())
            .filter(|s| !s.numbers.is_empty())
            .map(|s| {
                let fields = s.numbers.iter().map(|(i, range)| match range {
                    Some((a, b)) => json!([i, a.to_string(), b.to_string()]),
                    None => json!([i]),
                });
                (s.name.as_str(), fields.collect())
            })
            .collect();
        numbers.sort_unstable_by_key(|(name, _)| *name);
        Ok(json!({
            "statics": statics,
            "structs": structs.into_values().collect::<Vec<_>>(),
            "enums": enums.into_values().collect::<Vec<_>>(),
            "untagged": untagged,
            "tags": tags,
            "tagValues": tag_values,
            "never": never,
            "aligned": aligned,
            "shared": shared,
            "numbers": numbers,
            "functions": functions.into_values().collect::<Vec<_>>(),
        }))
    }
}

fn param(p: &proverb_erase::Param) -> J {
    match p.limits {
        Some(l) => json!([
            p.local.0,
            mode(p.mode),
            l.least.to_string(),
            l.most.to_string()
        ]),
        None => json!([p.local.0, mode(p.mode)]),
    }
}

fn mode(m: proverb_erase::Mode) -> &'static str {
    match m {
        proverb_erase::Mode::Value => "value",
        proverb_erase::Mode::Shared => "shared",
        proverb_erase::Mode::Mutable => "mutable",
    }
}

/// The compiler's erasure of a program in the canonical form, or its
/// error.
/// Each generic instance is specialized or an adapter to its function's
/// shared body as `policy` says.
fn canonical(
    checked: &proverb_erase::chapter13::Checked13<'_>,
    policy: Specialization,
) -> Result<(J, Program), Unbuilt> {
    use proverb_erase::chapter13::erase_with;
    let ir = erase_with(checked, checked.target(), policy, 1).map_err(|e| Unbuilt {
        why: format!("{e} at {:?}", e.path),
        by_rule: e.refusal().is_some(),
    })?;
    let tree = Canon { p: &ir }.program().map_err(|why| Unbuilt {
        why,
        by_rule: false,
    })?;
    Ok((tree, ir))
}

/// Why the compiler does not erase a program: a rule of the language says
/// so, or the compiler is at its limits.
#[derive(Debug)]
struct Unbuilt {
    why: String,
    by_rule: bool,
}

/// The statement count under which the comparisons' threshold policy
/// specializes a generic function: small enough that the corpus has generic
/// functions on both sides of it, so one program mixes specialized
/// instances with shared bodies.
pub const COMPARE_THRESHOLD: usize = 3;

/// The policies every comparison runs: the name of each in the Lean
/// model's output (the program, and its error), and how it is shown.
pub fn compared_policies() -> [(Specialization, &'static str, &'static str, &'static str); 3] {
    [
        (Specialization::AlwaysSpecialize, "erased", "error", ""),
        (
            Specialization::AlwaysShare,
            "shared",
            "sharedError",
            " (shared bodies)",
        ),
        (
            Specialization::Threshold(COMPARE_THRESHOLD),
            "threshold",
            "thresholdError",
            " (threshold)",
        ),
    ]
}

pub fn compare(root: &Path, only: Option<&str>, units: bool, verbose: bool) -> bool {
    let corpus = root.join("litmus-chapter13");
    match Model::Erase
        .output(root, &corpus)
        .and_then(|bytes| compare_rows(&corpus, &bytes, only, verbose, units))
    {
        Ok((n, bad, blocked)) => {
            println!(
                "erase: {n} programs compared with the Lean model, each specialized, through shared bodies and under a size threshold, {blocked} policies blocked, {bad} disagreements"
            );
            bad == 0 && blocked == 0
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// The model returns exactly one of an IR object or a message and path.
/// A missing path is different from an explicitly empty path.
fn outcome<'a>(row: &'a J, ok: &str, error: &str) -> Result<Result<&'a J, String>, String> {
    let invalid = || format!("invalid {ok} result from core-erase for {}", row["name"]);
    match (row.get(ok), row.get(error), row.get(format!("{error}Path"))) {
        (Some(ir @ J::Object(_)), None, None) => Ok(Ok(ir)),
        (None, Some(J::String(e)), Some(path)) => {
            let path: Vec<u64> = serde_json::from_value(path.clone()).map_err(|_| invalid())?;
            Ok(Err(format!("{e} at {path:?}")))
        }
        _ => Err(invalid()),
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Comparison {
    Equal,
    Blocked,
    Different,
}

fn compare_policy(want: &Result<&J, String>, got: &Result<J, Unbuilt>) -> Comparison {
    match (want, got) {
        (Ok(w), Ok(g)) if *w == g => Comparison::Equal,
        (Err(w), Err(g)) if *w == g.why && g.by_rule => Comparison::Equal,
        (Err(w), Err(g)) if *w == g.why => Comparison::Blocked,
        _ => Comparison::Different,
    }
}

/// Exercise the publication boundary on the very same erasure as the
/// comparison. A missing binding or unsupported closure stays on AOT.
/// Once selected, even an untaken function must produce a real object.
struct Objects {
    backends: [proverb_backend_cranelift::UnitBackend; 2],
    closures: usize,
    units: usize,
    unbound: usize,
    outside: usize,
    no_entry: usize,
}

impl Objects {
    fn new() -> Result<Self, String> {
        use proverb_backend_cranelift::{NativeOptions, UnitBackend};
        let backend = |optimize| {
            UnitBackend::new(&NativeOptions {
                optimize,
                retain_ir: false,
            })
        };
        Ok(Self {
            backends: [backend(false)?, backend(true)?],
            closures: 0,
            units: 0,
            unbound: 0,
            outside: 0,
            no_entry: 0,
        })
    }

    fn emit(&mut self, ir: Program) -> Result<(), String> {
        use proverb_codegen::{Options, PreparationError, Prepared, UnitRequest, VerifiedProgram};
        let Some(main) = ir
            .functions
            .iter()
            .position(|f| f.name == "main" && f.params.is_empty() && f.body.is_some())
        else {
            self.no_entry += 1;
            return Ok(());
        };
        let verified = VerifiedProgram::new(ir, 1)?;
        let options = Options::model_memory();
        let input = match Prepared::for_roots(verified.interface(), &options, &[main]) {
            Ok(input) => input,
            Err(PreparationError::MissingBinding(_)) => {
                self.unbound += 1;
                return Ok(());
            }
            Err(e) => return Err(e.to_string()),
        };
        let Some(requests) = UnitRequest::selected(&verified, &input) else {
            self.outside += 1;
            return Ok(());
        };
        self.closures += 1;
        for request in requests {
            let name = &request.function().name;
            let plan = request
                .plan()
                .ok_or_else(|| format!("cannot localize {name}"))?;
            let unit = plan.unit();
            for backend in &self.backends {
                let out = backend
                    .emit_unit(&unit, false)
                    .map_err(|e| format!("{name}: {e}"))?;
                if out.object.is_empty() || out.compiled_functions != 1 {
                    return Err(format!(
                        "expected one independently compiled body for {name}"
                    ));
                }
            }
            self.units += 1;
        }
        Ok(())
    }
}

fn compare_rows(
    corpus: &Path,
    bytes: &[u8],
    only: Option<&str>,
    verbose: bool,
    units: bool,
) -> Result<(usize, usize, usize), String> {
    let mut objects = units.then(Objects::new).transpose()?;
    let mut bad = 0;
    let mut blocked = 0;
    let n = Model::Erase.visit(corpus, bytes, only, |_, name, row, checked| {
        for (policy, ok, error, what) in compared_policies() {
            let want = outcome(row, ok, error)?;
            let got = match canonical(checked, policy) {
                Ok((tree, ir)) => {
                    if let Some(objects) = &mut objects {
                        objects
                            .emit(ir)
                            .map_err(|e| format!("{name}{what}: packed emission: {e}"))?;
                    }
                    Ok(tree)
                }
                Err(e) => Err(e),
            };
            match compare_policy(&want, &got) {
                Comparison::Equal => continue,
                Comparison::Blocked => {
                    blocked += 1;
                    eprintln!(
                        "{name}{what}: both erasers refused: {}",
                        got.unwrap_err().why
                    );
                    continue;
                }
                Comparison::Different => bad += 1,
            }
            match (&want, &got) {
                (Ok(_), Ok(_)) => eprintln!("{name}{what}: the erased programs differ"),
                (Ok(_), Err(g)) => {
                    eprintln!("{name}{what}: Lean erases it, the compiler: {}", g.why)
                }
                (Err(w), Ok(_)) => eprintln!("{name}{what}: the compiler erases it, Lean: {w}"),
                (Err(w), Err(g)) => eprintln!("{name}{what}: Lean: {w}; the compiler: {}", g.why),
            }
            if verbose {
                if let Ok(w) = &want {
                    eprintln!("  Lean:     {w}");
                }
                if let Ok(g) = &got {
                    eprintln!("  compiler: {g}");
                }
            }
        }
        Ok(())
    })?;
    if let Some(o) = objects {
        println!(
            "packed emission: {} closures, {} units, {} native objects, {} missing bindings, {} outside subset, {} without entry",
            o.closures,
            o.units,
            o.units * o.backends.len(),
            o.unbound,
            o.outside,
            o.no_entry
        );
    }
    Ok((n, bad, blocked))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_selected_fixture_needs_one_answer() {
        let dir = std::env::temp_dir().join(format!("erase-rows-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let empty = proverb_core::chapter13::Program::default();
        fs::write(
            dir.join("prelude.json"),
            serde_json::to_vec(&empty).unwrap(),
        )
        .unwrap();
        let ir = json!({"enums":[], "functions":[], "statics":[], "structs":[], "untagged":[], "tags":[], "tagValues":[], "never":[], "aligned":[], "shared":[], "numbers":[]});
        let answer =
            |name: &str| json!({"name":name, "erased":ir, "shared":ir, "threshold":ir}).to_string();
        for name in ["first", "second"] {
            let fixture = json!({"name":name, "accept":true, "program":empty});
            fs::write(dir.join(format!("{name}.accept.json")), fixture.to_string()).unwrap();
        }
        let compare =
            |rows: &str, filter| compare_rows(&dir, rows.as_bytes(), filter, false, false);
        let first = answer("first");
        let both = format!("{}\n{first}", answer("second"));
        assert_eq!(compare(&both, None), Ok((2, 0, 0)));
        assert_eq!(compare(&first, Some("first")), Ok((1, 0, 0)));
        assert!(compare(&first, None).unwrap_err().contains("second"));
        assert!(
            compare(&format!("{both}\n{first}"), None)
                .unwrap_err()
                .contains("twice")
        );
        assert!(
            compare(&format!("{both}\n{}", answer("extra")), None)
                .unwrap_err()
                .contains("extra")
        );
        assert!(compare(&both, Some("absent")).is_err());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn matching_refusals_succeed_only_by_a_rule() {
        let at = |n: u32, by_rule: bool| Unbuilt {
            why: format!("not built at [{n}]"),
            by_rule,
        };
        let want = Err(at(1, false).why);
        let compare = |got| compare_policy(&want, &got);
        assert_eq!(compare(Err(at(1, false))), Comparison::Blocked);
        assert_eq!(compare(Err(at(1, true))), Comparison::Equal);
        assert_eq!(compare(Err(at(2, false))), Comparison::Different);
        assert_eq!(compare(Err(at(2, true))), Comparison::Different);
        assert_eq!(compare(Ok(json!({}))), Comparison::Different);
    }

    #[test]
    fn a_policy_error_must_include_its_path_and_exclude_ir() {
        let read = |row: &J| outcome(row, "shared", "sharedError").map(|v| v.map(|_| ()));
        let mut row = json!({"sharedError":"unsupported"});
        assert!(read(&row).is_err());
        row["sharedErrorPath"] = json!([false]);
        assert!(read(&row).is_err());
        row["sharedErrorPath"] = json!([]);
        assert_eq!(read(&row), Ok(Err("unsupported at []".into())));
        row["shared"] = json!({});
        assert!(read(&row).is_err());
        assert!(read(&json!({})).is_err());
    }
}
