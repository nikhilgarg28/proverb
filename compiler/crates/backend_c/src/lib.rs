//! C11 generation from erased core. See README.md for the internal ABI.

mod emit;
mod foreign;
pub use foreign::{header, header_prepared, namespace_types};
use proverb_erase::*;
use std::fmt::Write;

pub use proverb_codegen::{Binding, Options, Prepared, Result};

pub fn c_type(ty: TypeId) -> String {
    format!("pv_t{}", ty.0)
}
pub fn c_function(id: usize) -> String {
    format!("pv_f{id}")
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
    let mut out = String::new();
    if let Binding::External(symbol) = binding {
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
    let prepared = Prepared::new(p, options)?;
    emit_prepared(&prepared)
}

/// Generate C after shared verification/preparation, timed separately by drivers.
pub fn emit_prepared(prepared: &Prepared<'_>) -> Result<String> {
    let p = prepared.program();
    let options = prepared.options();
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
    let called = prepared.called();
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

/// Add a host launcher only for an entry selected before erasure. The ordinary
/// Proverb main keeps internal linkage; this adapter has no caller obligations.
pub fn emit_executable_prepared(
    prepared: &Prepared<'_>,
    entry: proverb_codegen::Entry<'_>,
) -> Result<String> {
    entry.check_program(prepared.program())?;
    let mut out = emit_prepared(prepared)?;
    let id = entry.function();
    let f = &prepared.program().functions[id];
    out.push_str("\nint main(void) {\n");
    if prepared.program().types[f.result.0] == Type::Unit {
        writeln!(out, "  (void){}();\n  return 0;", c_function(id)).unwrap();
    } else {
        // The initial host launcher exposes POSIX's low-eight-bit exit status.
        writeln!(out, "  return (int)({}() & UINT32_C(255));", c_function(id)).unwrap();
    }
    out.push_str("}\n");
    Ok(out)
}
