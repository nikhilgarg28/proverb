//! `cargo xtask lean-compare erase`: the compiler's erasure of chapter 13
//! Core against the Lean model of it (`lean/Proverb/CoreSpec/Erase.lean`).
//!
//! The model's `core-erase` erases every accepted program of
//! `litmus-chapter13/` and prints it in the canonical form that file
//! describes: the runtime IR as trees, types and functions by name, a place
//! as a local and a path. The compiler's IR is put in the same form here and
//! the two compared as JSON values; where both fail, their messages must
//! agree.

use proverb_erase::chapter13::Specialization;
use proverb_erase::{
    Arg, Index, Op, Operand, Overflow, Place, Program, Proj, Root, Stmt, StmtId, Type, TypeId,
    Value,
};
use serde_json::{Value as J, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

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
            })
            .collect::<Vec<_>>();
        Ok(json!({ key: root, "path": path }))
    }

    fn operand(&self, o: &Operand) -> Result<J, String> {
        Ok(match *o {
            Operand::Read(ref p) => tagged("read", self.place(p)?),
            Operand::Function(f) => tagged("function", json!(self.p.functions[f].name)),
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
        })
    }

    fn args(&self, args: &[Arg]) -> Result<J, String> {
        args.iter()
            .map(|a| {
                Ok(match a {
                    Arg::Value(o) => tagged("value", self.operand(o)?),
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
            Stmt::Abort => json!("abort"),
            Stmt::End(l) => tagged("end", json!(l.0)),
            Stmt::SlotRelease(o) => tagged("slotRelease", self.operand(o)?),
            Stmt::CopyBytes(a, b, n) => tagged(
                "copyBytes",
                json!([self.operand(a)?, self.operand(b)?, self.operand(n)?]),
            ),
            other => return Err(format!("{other:?} has no canonical form")),
        })
    }

    fn program(&self) -> Result<J, String> {
        let statics = self
            .p
            .statics
            .iter()
            .map(|s| Ok(json!([s.name, self.ty(s.ty), self.operands(&s.init)?])))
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
                    "cAbi": matches!(f.linkage, proverb_erase::Linkage::C),
                    "params": f.params.iter().map(|p| json!([p.local.0, mode(p.mode)])).collect::<Vec<_>>(),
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
        Ok(json!({
            "statics": statics,
            "structs": structs.into_values().collect::<Vec<_>>(),
            "enums": enums.into_values().collect::<Vec<_>>(),
            "untagged": untagged,
            "functions": functions.into_values().collect::<Vec<_>>(),
        }))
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
) -> Result<J, String> {
    use proverb_erase::chapter13::erase_with;
    let located = |e: proverb_erase::Error| format!("{e} at {:?}", e.path);
    let ir = erase_with(checked, proverb_target::Target::LITTLE_64, policy, 1).map_err(located)?;
    Canon { p: &ir }.program()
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

pub fn compare(root: &Path, only: Option<&str>, verbose: bool) -> bool {
    let model = root.join("lean/.lake/build/bin/core-erase");
    if !model.is_file() {
        eprintln!("error: this comparison requires `cd lean && lake build core-erase`");
        return false;
    }
    let corpus = root.join("litmus-chapter13");
    let output = match Command::new(&model)
        .arg(&corpus)
        .arg(COMPARE_THRESHOLD.to_string())
        .output()
    {
        Ok(o) if o.status.success() => o,
        Ok(o) => {
            eprintln!(
                "error: core-erase failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            return false;
        }
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    match compare_rows(&corpus, &output.stdout, only, verbose) {
        Ok((n, bad)) => {
            println!(
                "erase: {n} programs compared with the Lean model, each specialized, through shared bodies and under a size threshold, {bad} disagreements"
            );
            bad == 0
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

fn answers(bytes: &[u8], only: Option<&str>) -> Result<BTreeMap<String, J>, String> {
    let mut rows = BTreeMap::new();
    for (i, line) in std::str::from_utf8(bytes)
        .map_err(|e| e.to_string())?
        .lines()
        .enumerate()
    {
        let row: J =
            serde_json::from_str(line).map_err(|e| format!("core-erase line {}: {e}", i + 1))?;
        let name = row["name"]
            .as_str()
            .ok_or_else(|| format!("core-erase line {} has no program name", i + 1))?;
        if only.is_some_and(|o| !name.contains(o)) {
            continue;
        }
        if rows.contains_key(name) {
            return Err(format!("core-erase returned {name} twice"));
        }
        rows.insert(name.to_owned(), row);
    }
    Ok(rows)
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

fn compare_rows(
    corpus: &Path,
    bytes: &[u8],
    only: Option<&str>,
    verbose: bool,
) -> Result<(usize, usize), String> {
    use proverb_core::chapter13::{Fixture, Program, terms};
    use proverb_store::terms::Store;
    use std::sync::Arc;

    let mut rows = answers(bytes, only)?;
    let read =
        |path: &Path| fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let mut base = Store::new();
    let prelude = read(&corpus.join("prelude.json"))?;
    let mut prelude: Program = terms::with_store(&mut base, || serde_json::from_str(&prelude))
        .map_err(|e| format!("prelude.json: {e}"))?;
    prelude.freeze();
    let base = Arc::new(base);
    // Drive coverage from the fixtures, never from the model's output.
    let mut paths = fs::read_dir(corpus)
        .and_then(|dir| {
            dir.map(|entry| entry.map(|e| e.path()))
                .collect::<std::io::Result<Vec<_>>>()
        })
        .map_err(|e| format!("{}: {e}", corpus.display()))?;
    paths.sort();
    let (mut n, mut bad) = (0, 0);
    for path in paths {
        if !path.to_string_lossy().ends_with(".accept.json") {
            continue;
        }
        let mut st = Store::over_sealed(base.clone());
        let text = read(&path)?;
        let f: Fixture = terms::with_store(&mut st, || serde_json::from_str(&text))
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let name = f.name.clone();
        if only.is_some_and(|o| !name.contains(o)) {
            continue;
        }
        let row = rows
            .remove(&name)
            .ok_or_else(|| format!("no unique core-erase answer for {name}"))?;
        let program = f.whole(&mut st, &prelude);
        let checked = proverb_erase::chapter13::Checked13::new(&mut st, &program)
            .map_err(|e| format!("{name}: compiler rejected an accepted program: {e}"))?;
        n += 1;
        for (policy, ok, error, what) in compared_policies() {
            let want = outcome(&row, ok, error)?;
            let got = canonical(&checked, policy);
            let agree = match (&want, &got) {
                (Ok(w), Ok(g)) => *w == g,
                (Err(w), Err(g)) => w == g,
                _ => false,
            };
            if !agree {
                bad += 1;
                match (&want, &got) {
                    (Ok(_), Ok(_)) => eprintln!("{name}{what}: the erased programs differ"),
                    (Ok(_), Err(g)) => eprintln!("{name}{what}: Lean erases it, the compiler: {g}"),
                    (Err(w), Ok(_)) => eprintln!("{name}{what}: the compiler erases it, Lean: {w}"),
                    (Err(w), Err(g)) => eprintln!("{name}{what}: Lean: {w}; the compiler: {g}"),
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
        }
    }
    if let Some((name, _)) = rows.first_key_value() {
        return Err(format!(
            "the model erased {name}, which the corpus does not hold"
        ));
    }
    if n == 0 {
        return Err("no matching accepted programs".into());
    }
    Ok((n, bad))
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
        let ir = json!({"enums":[], "functions":[], "statics":[], "structs":[], "untagged":[]});
        let answer =
            |name: &str| json!({"name":name, "erased":ir, "shared":ir, "threshold":ir}).to_string();
        for name in ["first", "second"] {
            let fixture = json!({"name":name, "accept":true, "program":empty});
            fs::write(dir.join(format!("{name}.accept.json")), fixture.to_string()).unwrap();
        }
        let compare = |rows: &str, filter| compare_rows(&dir, rows.as_bytes(), filter, false);
        let first = answer("first");
        let both = format!("{}\n{first}", answer("second"));
        assert_eq!(compare(&both, None), Ok((2, 0)));
        assert_eq!(compare(&first, Some("first")), Ok((1, 0)));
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
