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
    if p.zero_sized(ty) {
        return "void".into();
    }
    match p.types[ty.0] {
        Type::Integer { bits: 128, signed } => if signed { "pv_i128" } else { "pv_u128" }.into(),
        Type::Integer { bits, signed } => format!("{}int{bits}_t", if signed { "" } else { "u" }),
        Type::U32 => "uint32_t".into(),
        Type::Bool => "bool".into(),
        Type::Char => "uint32_t".into(),
        Type::Float(w) => format!("uint{w}_t"),
        Type::Unit => "pv_unit".into(),
        Type::Struct(i) => format!("pv_s{i}"),
        Type::Enum(i) => format!("pv_e{i}"),
        Type::Array(_, _) | Type::Slice(_) => format!("struct pv_a{}", ty.0),
        Type::FnPtr(..) => unreachable!("function pointer typedef has its own declarator"),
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
    if p.zero_sized(ty) {
        state[ty.0] = 2;
        return Ok(());
    }
    match p.types[ty.0] {
        Type::Struct(id) => {
            let d = &p.structs[id];
            for f in &d.fields {
                declaration(p, f.ty, state, out)?;
            }
            writeln!(out, "struct pv_s{id} {{").unwrap();
            for (i, f) in d
                .fields
                .iter()
                .enumerate()
                .filter(|(_, f)| !p.zero_sized(f.ty))
            {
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
            if d.variants
                .iter()
                .any(|v| v.fields.iter().any(|t| !p.zero_sized(*t)))
            {
                out.push_str("  union {\n");
                for (i, v) in d
                    .variants
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| v.fields.iter().any(|t| !p.zero_sized(*t)))
                {
                    out.push_str("    struct {\n");
                    for (j, t) in v
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(_, t)| !p.zero_sized(**t))
                    {
                        writeln!(out, "      {} f{j};", c_type(*t)).unwrap();
                    }
                    writeln!(out, "    }} v{i};").unwrap();
                }
                out.push_str("  } payload;\n");
            }
            out.push_str("};\n");
        }
        Type::Array(t, n) => {
            declaration(p, t, state, out)?;
            writeln!(out, "struct pv_a{} {{ {} data[{n}]; }};", ty.0, c_type(t)).unwrap();
        }
        Type::Slice(t) => {
            writeln!(
                out,
                "struct pv_a{} {{ {} *data; uint32_t len; }};",
                ty.0,
                c_type(t)
            )
            .unwrap();
        }
        Type::FnPtr(..) => (),
        // A pointer needs only its pointee's forward declaration.
        Type::Pointer(_)
        | Type::U32
        | Type::Integer { .. }
        | Type::Bool
        | Type::Char
        | Type::Float(_)
        | Type::Unit => (),
    }
    state[ty.0] = 2;
    Ok(())
}

pub(crate) fn prototype(p: &Program, f: &Function, name: &str) -> String {
    let params = f
        .params
        .iter()
        .filter(|a| !p.zero_sized(f.locals[a.local.0].ty))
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

/// The selected wide layout is private even for explicit trusted C bindings.
fn signature_uses_wide_integer(p: &Program, f: &Function) -> bool {
    let mut todo: Vec<_> = f
        .params
        .iter()
        .map(|arg| f.locals[arg.local.0].ty)
        .collect();
    todo.push(f.result);
    let mut seen = vec![false; p.types.len()];
    while let Some(t) = todo.pop() {
        if std::mem::replace(&mut seen[t.0], true) {
            continue;
        }
        match &p.types[t.0] {
            Type::Integer { bits: 128, .. } => return true,
            Type::Pointer(t) | Type::Array(t, _) | Type::Slice(t) => todo.push(*t),
            Type::Struct(id) => todo.extend(p.structs[*id].fields.iter().map(|f| f.ty)),
            Type::Enum(id) => todo.extend(
                p.enums[*id]
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().copied()),
            ),
            Type::FnPtr(params, ret) => {
                todo.extend(params.iter().map(|(_, ty)| *ty));
                todo.push(*ret);
            }
            Type::U32
            | Type::Integer { .. }
            | Type::Bool
            | Type::Char
            | Type::Float(_)
            | Type::Unit => (),
        }
    }
    false
}

fn trusted(p: &Program, id: usize, binding: &Binding, has_wide_integer: bool) -> Result<String> {
    let f = &p.functions[id];
    let mut out = String::new();
    if let Binding::External(symbol) = binding {
        if has_wide_integer && signature_uses_wide_integer(p, f) {
            return Err(format!(
                "{}: a C binding cannot use a private 128-bit integer representation",
                f.name
            ));
        }
        writeln!(out, "extern {};", prototype(p, f, symbol)).unwrap();
    }
    writeln!(out, "static inline {} {{", prototype(p, f, &c_function(id))).unwrap();
    let arg = |i: usize| format!("pv_l{}", f.params[i].local.0);
    match binding {
        Binding::AllocU32 => out.push_str("  uint32_t *p = malloc(sizeof(uint32_t));\n  if (!p) pv_abort(\"allocation failed\");\n  return p;\n"),
        Binding::InitU32 => writeln!(out, "  *{} = {};\n  return;", arg(0), arg(1)).unwrap(),
        Binding::ReadU32 | Binding::TakeU32 => writeln!(out, "  return *{};", arg(0)).unwrap(),
        Binding::FreeU32 => writeln!(out, "  free({});\n  return;", arg(0)).unwrap(),
        Binding::External(symbol) => {
            let args = (0..f.params.len()).filter(|i| !p.zero_sized(f.locals[f.params[*i].local.0].ty)).map(arg).collect::<Vec<_>>().join(", ");
            if p.zero_sized(f.result) { writeln!(out, "  {symbol}({args});\n  return;").unwrap(); }
            else { writeln!(out, "  return {symbol}({args});").unwrap(); }
        },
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
    integer_helpers(p, &mut out);
    let has_wide_integer = p
        .types
        .iter()
        .any(|ty| matches!(ty, Type::Integer { bits: 128, .. }));
    if has_wide_integer {
        out.push_str(r#"
#undef PV_HAS_NATIVE_INT128
#if defined(__SIZEOF_INT128__) && !defined(PROVERB_FORCE_PORTABLE_INT128)
# if defined(__has_builtin)
#  if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)
#   define PV_HAS_NATIVE_INT128
#  endif
# elif defined(__GNUC__) && __GNUC__ >= 5
#  define PV_HAS_NATIVE_INT128
# endif
#endif
#ifdef PV_HAS_NATIVE_INT128
#undef PV_HAS_NATIVE_INT128
"#);
        out.push_str(include_str!("int128_native.c"));
        out.push_str("#else\n");
        out.push_str(include_str!("int128_portable.c"));
        out.push_str("#endif\n");
    }
    target_assertions(p, &mut out);
    for i in 0..p.structs.len() {
        if p.types
            .iter()
            .position(|t| *t == Type::Struct(i))
            .is_some_and(|t| p.zero_sized(TypeId(t)))
        {
            continue;
        }
        writeln!(out, "typedef struct pv_s{i} pv_s{i};").unwrap();
    }
    for i in 0..p.enums.len() {
        writeln!(out, "typedef struct pv_e{i} pv_e{i};").unwrap();
    }
    for i in 0..p.types.len() {
        if let Type::FnPtr(args, ret) = &p.types[i] {
            let args = args
                .iter()
                .filter(|(_, t)| !p.zero_sized(*t))
                .map(|(m, t)| {
                    format!(
                        "{}{}",
                        c_type(*t),
                        if *m == Mode::Value { "" } else { " *" }
                    )
                })
                .collect::<Vec<_>>();
            writeln!(
                out,
                "typedef {} (*{})({});",
                c_type(*ret),
                c_type(TypeId(i)),
                if args.is_empty() {
                    "void".into()
                } else {
                    args.join(", ")
                }
            )
            .unwrap();
            continue;
        }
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
    for (i, s) in p.statics.iter().enumerate() {
        if !prepared.emits_static(i) || p.zero_sized(s.ty) {
            continue;
        }
        let init = s
            .init
            .iter()
            .map(|o| match o {
                Operand::U32(n) => format!("UINT32_C({n})"),
                Operand::Integer {
                    bits: 8,
                    signed: false,
                    value,
                } => format!("UINT8_C({value})"),
                Operand::Bool(b) => b.to_string(),
                Operand::Char(n) => format!("UINT32_C({n})"),
                _ => unreachable!(),
            })
            .collect::<Vec<_>>()
            .join(", ");
        let init = if matches!(p.types[s.ty.0], Type::Array(..)) {
            format!("{{ .data = {{{init}}} }}")
        } else {
            init
        };
        writeln!(out, "static const {} pv_static{i} = {init};", c_type(s.ty)).unwrap();
    }
    foreign::type_aliases(p, &mut out);
    foreign::published_aliases(p, &mut out);
    for (id, f) in p.functions.iter().enumerate() {
        if prepared.emits(id) {
            writeln!(out, "static inline {};", prototype(p, f, &c_function(id))).unwrap();
        }
    }
    let bodies = map_items(p.functions.len(), options.threads, |id| {
        let f = &p.functions[id];
        if !prepared.emits(id) {
            Ok(String::new())
        } else if f.body.is_some() {
            Ok(emit::function(p, id))
        } else {
            let binding = options
                .bindings
                .get(&f.name)
                .ok_or_else(|| format!("{}: no trusted runtime binding was supplied", f.name))?;
            trusted(p, id, binding, has_wide_integer)
        }
    });
    for body in bodies {
        out.push_str(&body?);
    }
    foreign::definitions(prepared, &mut out);
    Ok(namespace_types(p, &out))
}

/// Field spelling in an emitted struct, for host code using the internal ABI.
pub fn field_name(p: &Program, id: usize, field: usize) -> String {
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
typedef void pv_unit;
#if defined(__clang__) || defined(__GNUC__)
# define PV_UNREACHABLE() __builtin_unreachable()
#elif defined(_MSC_VER)
# define PV_UNREACHABLE() __assume(0)
#else
# define PV_UNREACHABLE() do {} while (1)
#endif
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

/// C11 helpers avoid signed overflow, negative shifts and integer-promotion UB.
fn integer_helpers(p: &Program, out: &mut String) {
    for bits in [8, 16, 32, 64] {
        if !p
            .types
            .iter()
            .any(|t| matches!(t, Type::Integer { bits: b, .. } if *b == bits))
        {
            continue;
        }
        let u = format!("uint{bits}_t");
        let i = format!("int{bits}_t");
        writeln!(out, "static inline {i} pv_decode_i{bits}({u} x) {{ return x <= INT{bits}_MAX ? ({i})x : ({i})(-1 - ({i})(UINT{bits}_MAX - x)); }}").unwrap();
        for signed in [false, true] {
            if !p.types.contains(&Type::Integer { bits, signed }) {
                continue;
            }
            let prefix = if signed { "i" } else { "u" };
            let ty = if signed { &i } else { &u };
            let tag = format!("{prefix}{bits}");
            for op in [
                "add", "sub", "mul", "div", "mod", "shl", "shr", "band", "bor", "bxor",
            ] {
                let rhs = if matches!(op, "shl" | "shr") {
                    "uint32_t"
                } else {
                    ty
                };
                write!(out, "static inline {ty} pv_{op}_{tag}({ty} a, {rhs} b) {{ ").unwrap();
                let decode = |x: &str| {
                    if signed {
                        format!("pv_decode_i{bits}(({u})({x}))")
                    } else {
                        format!("({u})({x})")
                    }
                };
                let body = match op {
                    "add" if signed => format!(
                        "if ((b > 0 && a > INT{bits}_MAX - b) || (b < 0 && a < INT{bits}_MIN - b)) pv_abort(\"integer addition overflow\"); return ({ty})(a + b);"
                    ),
                    "sub" if signed => format!(
                        "if ((b < 0 && a > INT{bits}_MAX + b) || (b > 0 && a < INT{bits}_MIN + b)) pv_abort(\"integer subtraction overflow\"); return ({ty})(a - b);"
                    ),
                    "add" => format!(
                        "if ((uint64_t)b > (uint64_t)UINT{bits}_MAX - a) pv_abort(\"integer addition overflow\"); return ({ty})((uint64_t)a + b);"
                    ),
                    "sub" => format!(
                        "if (a < b) pv_abort(\"integer subtraction overflow\"); return ({ty})(a - b);"
                    ),
                    "mul" if signed => format!(
                        "uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); uint64_t limit = (uint64_t)INT{bits}_MAX + (uint64_t)neg; if (y && x > limit / y) pv_abort(\"integer multiplication overflow\"); return pv_decode_i{bits}(({u})(neg ? UINT64_C(0) - x*y : x*y));"
                    ),
                    "mul" => format!(
                        "if (b && (uint64_t)a > (uint64_t)UINT{bits}_MAX / b) pv_abort(\"integer multiplication overflow\"); return ({ty})((uint64_t)a * b);"
                    ),
                    "div" if signed => format!(
                        "if (a == INT{bits}_MIN && b == -1) pv_abort(\"integer division overflow\"); return ({ty})(a / b);"
                    ),
                    "div" => "return a / b;".into(),
                    "mod" => "return a % b;".into(),
                    "shl" => format!("return {};", decode(&format!("(uint64_t)({u})a << b"))),
                    "shr" if signed => format!(
                        "return a < 0 ? ({ty})(-1 - ({ty})((uint64_t)(-(a + 1)) >> b)) : ({ty})((uint64_t)a >> b);"
                    ),
                    "shr" => "return a >> b;".into(),
                    _ => {
                        let op = match op {
                            "band" => "&",
                            "bor" => "|",
                            _ => "^",
                        };
                        format!("return {};", decode(&format!("({u})a {op} ({u})b")))
                    }
                };
                writeln!(out, "{body} }}").unwrap();
            }
        }
    }
}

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

/// A C translation unit may be compiled later, so check the assumptions there.
pub(crate) fn target_assertions(p: &Program, out: &mut String) {
    if let Some(t) = p.target {
        writeln!(
            out,
            "#include <limits.h>\n_Static_assert(CHAR_BIT == 8, \"Proverb requires 8-bit bytes\");\n_Static_assert(sizeof(void *) * CHAR_BIT == {}, \"Proverb target pointer width mismatch\");",
            t.pointer_width.bits()
        )
        .unwrap();
        let endian = match t.endian {
            proverb_target::Endian::Little => "__ORDER_LITTLE_ENDIAN__",
            proverb_target::Endian::Big => "__ORDER_BIG_ENDIAN__",
        };
        writeln!(out, "#if !defined(__BYTE_ORDER__) || !defined({endian})\n#error Proverb requires target byte order information\n#elif __BYTE_ORDER__ != {endian}\n#error Proverb target byte order mismatch\n#endif").unwrap();
    }
}
