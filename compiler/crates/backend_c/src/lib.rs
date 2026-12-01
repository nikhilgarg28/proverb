//! C11 generation from erased core. See README.md for the internal ABI.

mod emit;
mod foreign;
pub use foreign::{header, namespace_types};
use proverb_erase::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Clone, Debug)]
pub enum Binding {
    AllocU32,
    InitU32,
    ReadU32,
    TakeU32,
    FreeU32,
    /// The supplied implementation must satisfy the original core contract.
    External(String),
}
#[derive(Clone, Debug, Default)]
pub struct Options {
    pub bindings: BTreeMap<String, Binding>,
    pub threads: usize,
}
impl Options {
    pub fn model_memory() -> Self {
        Self {
            bindings: [
                ("alloc", Binding::AllocU32),
                ("init", Binding::InitU32),
                ("read", Binding::ReadU32),
                ("take", Binding::TakeU32),
                ("free", Binding::FreeU32),
            ]
            .into_iter()
            .map(|(n, b)| (n.to_string(), b))
            .collect(),
            threads: 0,
        }
    }
}
pub type Result<T> = std::result::Result<T, String>;

pub fn c_type(ty: TypeId) -> String {
    format!("pv_t{}", ty.0)
}
pub fn c_function(id: usize) -> String {
    format!("pv_f{id}")
}

fn calls(f: &Function, id: StmtId, out: &mut BTreeSet<usize>) {
    let s = &f.statements[id.0];
    match s {
        Stmt::Assign(_, Value::Call(id, _)) => {
            out.insert(*id);
        }
        Stmt::Block(ss) => {
            for s in ss {
                calls(f, *s, out);
            }
        }
        Stmt::If(_, a, b) => {
            calls(f, *a, out);
            calls(f, *b, out);
        }
        Stmt::Case(_, arms) => {
            for a in arms {
                calls(f, a.body, out);
            }
        }
        Stmt::Loop(_, b) => calls(f, *b, out),
        _ => (),
    }
}

fn representation(p: &Program, ty: TypeId) -> String {
    match p.types[ty.0] {
        Type::U32 => "uint32_t".into(),
        Type::Bool => "bool".into(),
        Type::Unit => "pv_unit".into(),
        Type::Struct(i) => format!("pv_s{i}"),
        Type::Enum(i) => format!("pv_e{i}"),
        // Pointee types are interned before pointers, so aliases keep even
        // deep reference chains linear in size.
        Type::Pointer(t) => format!("{} *", c_type(t)),
    }
}

fn declaration(p: &Program, ty: TypeId, state: &mut [u8], out: &mut String) -> Result<()> {
    if state[ty.0] == 2 {
        return Ok(());
    }
    if state[ty.0] == 1 {
        return Err("recursive aggregate has no finite C layout".into());
    }
    state[ty.0] = 1;
    match p.types[ty.0] {
        Type::Struct(id) => {
            let d = &p.structs[id];
            for f in &d.fields {
                declaration(p, f.ty, state, out)?;
            }
            writeln!(out, "struct pv_s{id} {{").unwrap();
            if d.fields.is_empty() {
                out.push_str("  unsigned char empty;\n");
            }
            for (i, f) in d.fields.iter().enumerate() {
                writeln!(out, "  {} {};", c_type(f.ty), field_name(p, id, i)).unwrap();
            }
            out.push_str("};\n");
        }
        Type::Enum(id) => {
            let d = &p.enums[id];
            for v in &d.variants {
                for t in &v.fields {
                    declaration(p, *t, state, out)?;
                }
            }
            writeln!(out, "struct pv_e{id} {{\n  uint32_t tag;").unwrap();
            if d.variants.iter().any(|v| !v.fields.is_empty()) {
                out.push_str("  union {\n");
                for (i, v) in d
                    .variants
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| !v.fields.is_empty())
                {
                    out.push_str("    struct {\n");
                    for (j, t) in v.fields.iter().enumerate() {
                        writeln!(out, "      {} f{j};", c_type(*t)).unwrap();
                    }
                    writeln!(out, "    }} v{i};").unwrap();
                }
                out.push_str("  } payload;\n");
            }
            out.push_str("};\n");
        }
        // A pointer needs only its pointee's forward declaration.
        Type::Pointer(_) | Type::U32 | Type::Bool | Type::Unit => (),
    }
    state[ty.0] = 2;
    Ok(())
}

pub(crate) fn prototype(f: &Function, name: &str) -> String {
    let params = f
        .params
        .iter()
        .map(|p| {
            let star = if p.mode == Mode::Value { "" } else { " *" };
            format!("{}{star} pv_l{}", c_type(f.locals[p.local.0].ty), p.local.0)
        })
        .collect::<Vec<_>>();
    format!(
        "{} {name}({})",
        c_type(f.result),
        if params.is_empty() {
            "void".into()
        } else {
            params.join(", ")
        }
    )
}

fn trusted(p: &Program, id: usize, binding: &Binding) -> Result<String> {
    let f = &p.functions[id];
    let u32_ = |t: TypeId| p.types[t.0] == Type::U32;
    let unit = |t: TypeId| p.types[t.0] == Type::Unit;
    let ptr = |t: TypeId| matches!(p.types[t.0], Type::Pointer(t) if u32_(t));
    let ts: Vec<_> = f.params.iter().map(|a| f.locals[a.local.0].ty).collect();
    let valid = f.params.iter().all(|a| a.mode == Mode::Value)
        && match binding {
            Binding::AllocU32 => ts.is_empty() && ptr(f.result),
            Binding::InitU32 => ts.len() == 2 && ptr(ts[0]) && u32_(ts[1]) && unit(f.result),
            Binding::ReadU32 | Binding::TakeU32 => ts.len() == 1 && ptr(ts[0]) && u32_(f.result),
            Binding::FreeU32 => ts.len() == 1 && ptr(ts[0]) && unit(f.result),
            Binding::External(_) => true,
        };
    if !valid && !matches!(binding, Binding::External(_)) {
        return Err(format!(
            "{}: trusted binding does not match its erased signature",
            f.name
        ));
    }
    let mut out = String::new();
    if let Binding::External(symbol) = binding {
        if symbol.starts_with("pv_")
            || symbol.is_empty()
            || !symbol
                .bytes()
                .enumerate()
                .all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit()))
        {
            return Err(format!(
                "{}: external binding must be a C identifier outside the pv_ namespace",
                f.name
            ));
        }
        writeln!(out, "extern {};", prototype(f, symbol)).unwrap();
    }
    writeln!(out, "static inline {} {{", prototype(f, &c_function(id))).unwrap();
    let arg = |i: usize| format!("pv_l{}", f.params[i].local.0);
    match binding {
        Binding::AllocU32 => out.push_str("  uint32_t *p = malloc(sizeof(uint32_t));\n  if (!p) pv_abort(\"allocation failed\");\n  return p;\n"),
        Binding::InitU32 => writeln!(out, "  *{} = {};\n  return (pv_unit){{0}};", arg(0), arg(1)).unwrap(),
        Binding::ReadU32 | Binding::TakeU32 => writeln!(out, "  return *{};", arg(0)).unwrap(),
        Binding::FreeU32 => writeln!(out, "  free({});\n  return (pv_unit){{0}};", arg(0)).unwrap(),
        Binding::External(symbol) => writeln!(out, "  return {symbol}({});", (0..f.params.len()).map(arg).collect::<Vec<_>>().join(", ")).unwrap(),
    }
    out.push_str("}\n");
    Ok(out)
}

/// Emit a translation unit from valid erased IR, without choosing a host
/// entry point. The caller supplies any external bindings used by the program.
pub fn emit(p: &Program, options: &Options) -> Result<String> {
    foreign::validate_interface(p)?;
    let mut out = String::from(RUNTIME);
    for i in 0..p.structs.len() {
        writeln!(out, "typedef struct pv_s{i} pv_s{i};").unwrap();
    }
    for i in 0..p.enums.len() {
        writeln!(out, "typedef struct pv_e{i} pv_e{i};").unwrap();
    }
    for i in 0..p.types.len() {
        writeln!(
            out,
            "typedef {} {};",
            representation(p, TypeId(i)),
            c_type(TypeId(i))
        )
        .unwrap();
    }
    let mut state = vec![0; p.types.len()];
    for i in 0..p.types.len() {
        declaration(p, TypeId(i), &mut state, &mut out)?;
    }
    foreign::type_aliases(p, &mut out);
    foreign::published_aliases(p, &mut out);
    let mut called = BTreeSet::new();
    for f in &p.functions {
        if let Some(b) = &f.body {
            calls(f, *b, &mut called);
        }
    }
    for (id, f) in p.functions.iter().enumerate() {
        if f.body.is_some() || called.contains(&id) {
            writeln!(out, "static inline {};", prototype(f, &c_function(id))).unwrap();
        }
    }
    let bodies = map_items(p.functions.len(), options.threads, |id| {
        let f = &p.functions[id];
        if f.body.is_some() {
            Ok(emit::function(p, id))
        } else if called.contains(&id) {
            let binding = options
                .bindings
                .get(&f.name)
                .ok_or_else(|| format!("{}: no trusted runtime binding was supplied", f.name))?;
            trusted(p, id, binding)
        } else {
            Ok(String::new())
        }
    });
    for body in bodies {
        out.push_str(&body?);
    }
    foreign::definitions(p, &mut out);
    Ok(namespace_types(p, &out))
}

pub(crate) fn field_name(p: &Program, id: usize, field: usize) -> String {
    let d = &p.structs[id];
    if d.linkage.is_internal() {
        format!("f{field}")
    } else {
        d.fields[field].name.clone()
    }
}

const RUNTIME: &str = r#"/* Generated from checked Proverb core. Internal C11 representation. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
typedef struct { unsigned char empty; } pv_unit;
_Noreturn static inline void pv_abort(const char *reason) {
  fputs("proverb: ", stderr); fputs(reason, stderr); fputc('\n', stderr);
  abort();
}
static inline uint32_t pv_add(uint32_t a, uint32_t b) {
  uint64_t r = (uint64_t)a + b;
  if (r > UINT32_MAX) pv_abort("integer addition overflow");
  return (uint32_t)r;
}
static inline uint32_t pv_sub(uint32_t a, uint32_t b) {
  if (a < b) pv_abort("integer subtraction overflow");
  return a - b;
}
static inline uint32_t pv_mul(uint32_t a, uint32_t b) {
  uint64_t r = (uint64_t)a * b;
  if (r > UINT32_MAX) pv_abort("integer multiplication overflow");
  return (uint32_t)r;
}
"#;
