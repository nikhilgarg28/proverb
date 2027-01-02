//! C11 generation from erased core. See README.md for the internal ABI.

mod emit;
mod fold;
mod foreign;
mod modules;
mod names;
pub use foreign::{header, header_prepared, namespace_types};
use modules::Split;
pub use modules::{Source, Sources};
pub use names::function as c_function;
use proverb_codegen::{
    Reference,
    native_layout::{Layout, Tag},
    references,
};
use proverb_codegen::{address_operand, native_layout};
use proverb_erase::*;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::sync::atomic::{AtomicBool, Ordering};

pub use proverb_codegen::{Binding, Options, Prepared, Result};

/// What to compile generated C with, besides the optimization level. The second
/// flag makes a function with a frame of a page or more touch each page of it
/// in order, so that a stack overflow always faults on the guard page. Clang
/// has no such code for macOS and would say so in every build.
pub const COMPILER_FLAGS: &[&str] = if cfg!(target_os = "macos") {
    &["-std=c11"]
} else {
    &["-std=c11", "-fstack-clash-protection"]
};

/// Type spelling for code using the generated implementation ABI.
pub fn c_type(p: &Program, ty: TypeId) -> String {
    direct_type(p, ty).unwrap_or_else(|| {
        let suffix = match p.types[ty.0] {
            Type::Array(_, _) => "array",
            Type::Slice(_) => "slice",
            Type::Pointer(_) => "pointer",
            Type::FnPtr(..) => "function",
            _ => "type",
        };
        format!("pv_t{}_{suffix}", ty.0)
    })
}

fn direct_type(p: &Program, ty: TypeId) -> Option<String> {
    if p.zero_sized(ty) {
        return Some("void".into());
    }
    match p.types[ty.0] {
        Type::Struct(id) => Some(names::aggregate(p, false, id)),
        // The public header represents some enums differently. Keep their
        // value typedef separate from the tag of the implementation struct.
        Type::Enum(id) if p.enums[id].linkage.is_internal() => Some(names::aggregate(p, true, id)),
        Type::Enum(_)
        | Type::Array(..)
        | Type::Slice(_)
        | Type::Pointer(_)
        | Type::FnPtr(..)
        | Type::ForeignFn => None,
        _ => Some(representation(p, ty)),
    }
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
        Type::Struct(i) => names::aggregate(p, false, i),
        Type::Enum(i) => names::aggregate(p, true, i),
        Type::Array(_, _) | Type::Slice(_) => format!("struct pv_a{}", ty.0),
        Type::FnPtr(..) => unreachable!("function pointer typedef has its own declarator"),
        Type::ForeignFn => "pv_foreign".into(),
        // Pointee types are interned before pointers, so aliases keep even
        // deep reference chains linear in size.
        Type::Pointer(t) => format!("{} *", c_type(p, t)),
    }
}

/// The definition of a type and of those it contains. A C header names the
/// fields as their source does.
fn declaration(
    p: &Program,
    ty: TypeId,
    header: Option<&Header>,
    layouts: &[Layout],
    state: &mut [u8],
    out: &mut String,
) -> Result<()> {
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
                declaration(p, f.ty, header, layouts, state, out)?;
            }
            let name = names::aggregate(p, false, id);
            writeln!(out, "struct {name} {{").unwrap();
            // The struct's own alignment, on its first field. C refuses one
            // below the field's, so the field's stands beside it.
            let mut align = d.align;
            for (i, f) in d
                .fields
                .iter()
                .enumerate()
                .filter(|(_, f)| !p.zero_sized(f.ty))
            {
                let ty = foreign::field_type(p, header, &d.name, i, f.ty);
                if let Some(n) = align.take() {
                    write!(out, "  _Alignas({ty}) _Alignas({n})").unwrap();
                }
                let field = proverb_codegen::c_beside(&ty, &field_name(p, id, i));
                writeln!(out, "  {field};").unwrap();
            }
            out.push_str("};\n");
        }
        Type::Enum(id) => {
            let d = &p.enums[id];
            for v in &d.variants {
                for t in &v.fields {
                    declaration(p, *t, header, layouts, state, out)?;
                }
            }
            if let Some(header) = header {
                foreign::tagged_enum(p, id, header, out);
                state[ty.0] = 2;
                return Ok(());
            }
            let name = names::aggregate(p, true, id);
            if let Some(tag) = number(p, id, &layouts[ty.0]) {
                numbered(p, ty, id, layouts, tag, out);
                state[ty.0] = 2;
                return Ok(());
            }
            writeln!(out, "struct {name} {{").unwrap();
            // a union stores no tag (`types.union`)
            if let Some(bits) = p.tag_bits(id) {
                writeln!(out, "  uint{bits}_t tag;").unwrap();
            }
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
                        writeln!(out, "      {} f{j};", c_type(p, *t)).unwrap();
                    }
                    let member = names::variant(p, id, i);
                    writeln!(out, "    }} {member};").unwrap();
                }
                out.push_str("  } payload;\n");
            }
            out.push_str("};\n");
            if let Some(bits) = p.tag_bits(id) {
                for i in 0..d.variants.len() {
                    let (tag, n) = (names::tag(p, id, i), p.tag_value(id, i));
                    writeln!(out, "#define {tag} UINT{bits}_C({n})").unwrap();
                }
            }
        }
        Type::Array(t, n) => {
            declaration(p, t, header, layouts, state, out)?;
            writeln!(
                out,
                "struct pv_a{} {{ {} data[{n}]; }};",
                ty.0,
                c_type(p, t)
            )
            .unwrap();
        }
        Type::Slice(t) => {
            writeln!(
                out,
                "struct pv_a{} {{ {} *data; uint{}_t len; }};",
                ty.0,
                c_type(p, t),
                p.pointer_bits()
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
        | Type::ForeignFn
        | Type::Float(_)
        | Type::Unit => (),
    }
    state[ty.0] = 2;
    Ok(())
}

/// The number that says which variant an enum is, if C isn't told how it lies
/// in memory: neither a union nor one with a declared tag.
fn number<'l>(p: &Program, id: usize, l: &'l Layout) -> Option<&'l Tag> {
    l.tag.as_ref().filter(|_| p.enums[id].tag.is_none())
}

/// An enum of Proverb's own layout: a union of the number, as `pv_tag`, and of
/// the variants, each with all that it stores. The padding is written out, since
/// fields can lie before and after the number of another variant.
fn numbered(p: &Program, ty: TypeId, id: usize, layouts: &[Layout], tag: &Tag, out: &mut String) {
    let d = &p.enums[id];
    writeln!(
        out,
        "struct {} {{\n  union {{",
        names::aggregate(p, true, id)
    )
    .unwrap();
    let mut member = |name: &str, mut parts: Vec<(u32, u32, String)>| {
        if parts.is_empty() {
            return;
        }
        parts.sort_by_key(|part| part.0);
        out.push_str("    struct {");
        let mut end = 0;
        for (i, (at, size, part)) in parts.iter().enumerate() {
            if *at > end {
                write!(out, " unsigned char pv_p{i}[{}];", at - end).unwrap();
            }
            write!(out, " {part};").unwrap();
            end = at + size;
        }
        writeln!(out, " }} {name};").unwrap();
    };
    let number = |bytes: u32| {
        let n = (tag.at, tag.read(), format!("uint{}_t pv_n", 8 * tag.read()));
        let high =
            (tag.high().filter(|_| bytes == 16)).map(|at| (at, 8, "uint64_t pv_high".into()));
        std::iter::once(n).chain(high)
    };
    if tag.bytes > 0 {
        member("pv_tag", number(tag.read()).collect());
    }
    for (i, v) in d.variants.iter().enumerate() {
        let mut parts = vec![];
        if tag.writes(i).next().is_some() {
            parts.extend(number(tag.bytes));
        }
        for (j, t) in v.fields.iter().enumerate() {
            if !p.zero_sized(*t) {
                let (at, size) = (layouts[ty.0].variants[i][j], layouts[t.0].size);
                parts.push((at, size, format!("{} f{j}", c_type(p, *t))));
            }
        }
        member(&names::variant(p, id, i), parts);
    }
    out.push_str("  } payload;\n};\n");
    for i in 0..d.variants.len() {
        if let Some(n) = tag.value(i).filter(|_| tag.bytes > 0) {
            let (name, bits) = (names::tag(p, id, i), 8 * tag.read());
            writeln!(out, "#define {name} UINT{bits}_C({n})").unwrap();
        }
    }
}

enum ParamNames<'a> {
    Omit,
    Numbered,
    Source(&'a [String]),
}

fn prototype(p: &Program, f: &Function, name: &str, locals: ParamNames<'_>) -> String {
    let params = f
        .params
        .iter()
        .filter_map(|a| {
            let ty = f.locals[a.local.0].ty;
            if p.zero_sized(ty) {
                return None;
            }
            let star = if a.mode == Mode::Value { "" } else { " *" };
            let name = match locals {
                ParamNames::Omit => String::new(),
                ParamNames::Numbered => format!(" pv_l{}", a.local.0),
                ParamNames::Source(names) => format!(" {} PV_UNUSED", names[a.local.0]),
            };
            Some(format!("{}{star}{name}", c_type(p, ty)))
        })
        .collect::<Vec<_>>();
    format!(
        "{} {name}({})",
        c_type(p, f.result),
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
            | Type::ForeignFn
            | Type::Float(_)
            | Type::Unit => (),
        }
    }
    false
}

/// The body of a function that calls the C function `callee` with its own
/// arguments. C takes and gives the part of a value that it sees.
fn foreign_call(p: &Program, f: &Function, callee: &str) -> String {
    let args = foreign::passed(p, f);
    if p.zero_sized(f.result) {
        return format!("  {callee}({args});\n  return;\n");
    }
    format!(
        "  {} r;\n  {} = {callee}({args});\n  return r;\n",
        c_type(p, f.result),
        within(p, "r".into(), f.result, &p.c_value(f.result).0)
    )
}

/// A function that calls the address in its first parameter with the others.
fn through(p: &Program, id: usize, address: &Param, prefix: &str) -> String {
    let f = &p.functions[id];
    let ty = foreign::imported(p, f, "(*)");
    format!(
        "{prefix}{} {{\n{}}}\n",
        prototype(p, f, &c_function(p, id), ParamNames::Numbered),
        foreign_call(p, f, &format!("(({ty})pv_l{})", address.local.0))
    )
}

fn trusted(
    p: &Program,
    id: usize,
    binding: &Binding,
    has_wide_integer: bool,
    prefix: &str,
) -> Result<String> {
    let f = &p.functions[id];
    let mut out = String::new();
    if let Binding::External(symbol) = binding {
        if has_wide_integer && signature_uses_wide_integer(p, f) {
            return Err(format!(
                "{}: a C binding cannot use a private 128-bit integer representation",
                f.name
            ));
        }
        // Declared under a name of its own: the C library headers of the
        // runtime may declare the symbol with C types that this unit's own
        // names are not compatible with.
        writeln!(
            out,
            "extern {} PV_SYMBOL({symbol});",
            foreign::imported(p, f, &format!("pv_x{id}"))
        )
        .unwrap();
    }
    writeln!(
        out,
        "{prefix}{} {{",
        prototype(p, f, &c_function(p, id), ParamNames::Numbered)
    )
    .unwrap();
    let arg = |i: usize| format!("pv_l{}", f.params[i].local.0);
    match binding {
        Binding::AllocU32 => out.push_str("  uint32_t *p = malloc(sizeof(uint32_t));\n  if (!p) pv_abort(\"allocation failed\");\n  return p;\n"),
        Binding::InitU32 => writeln!(out, "  *{} = {};\n  return;", arg(0), arg(1)).unwrap(),
        Binding::ReadU32 | Binding::TakeU32 => writeln!(out, "  return *{};", arg(0)).unwrap(),
        Binding::Free => writeln!(out, "  free({});\n  return;", arg(0)).unwrap(),
        // C11 takes only a nonzero multiple of the alignment as the size, and
        // macOS only an alignment of a pointer or more. Any block of at least
        // the size and alignment asked for meets the contract.
        Binding::AlignedAlloc => writeln!(
            out,
            "  size_t n = {1} == 0 ? 1 : {1};\n  size_t a = {0} < sizeof(void*) ? sizeof(void*) : {0};\n  if (n > SIZE_MAX - (a - 1)) pv_abort(\"allocation failed\");\n  n = (n + a - 1) & ~(a - 1);\n  void *p = aligned_alloc(a, n);\n  if (!p) pv_abort(\"allocation failed\");\n  return p;",
            arg(0),
            arg(1)
        )
        .unwrap(),
        Binding::External(_) => out.push_str(&foreign_call(p, f, &format!("pv_x{id}"))),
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
    emit_documented(prepared, &Sources::default())
}

pub fn emit_documented(prepared: &Prepared<'_>, sources: &Sources) -> Result<String> {
    let mut files = generate(prepared, sources, None)?;
    Ok(files.remove("program.c").unwrap())
}

pub fn emit_modules(
    prepared: &Prepared<'_>,
    sources: &Sources,
) -> Result<std::collections::BTreeMap<String, String>> {
    generate(prepared, sources, Some(Split::new(prepared, sources)))
}

fn generate(
    prepared: &Prepared<'_>,
    sources: &Sources,
    mut split: Option<Split>,
) -> Result<std::collections::BTreeMap<String, String>> {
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
        // Each limb is already in target byte order. Order the limbs as the
        // target orders the bytes of a single 128-bit scalar (bytes.order).
        let (first, second) = match p.target.unwrap_or_default().endian {
            proverb_target::Endian::Little => ("lo", "hi"),
            proverb_target::Endian::Big => ("hi", "lo"),
        };
        // The C compiler independently checks the target layout in
        // layout_assertions. Do not take the fallback's alignment from
        // the very table those assertions are meant to check. The wide
        // integer ABI on s390x and AMDGPU uses eight-byte alignment.
        writeln!(
            out,
            r#"typedef struct {{
#if defined(__s390x__) || defined(__AMDGCN__) || defined(__amdgcn__)
    _Alignas(8)
#else
    _Alignas(16)
#endif
    uint64_t {first};
    uint64_t {second};
}} pv_u128;"#
        )
        .unwrap();
        out.push_str(include_str!("int128_portable.c"));
        out.push_str("#endif\n");
        out.push_str(WIDE_SHIFTS);
        out.push_str(WIDE_UNARY);
        wide_conversions(p, &mut out);
    }
    if p.uses_atomics() {
        out.push_str(ATOMICS);
    }
    if p.uses_slot_stack() {
        if let Some(layout) = &split {
            layout.alias("pv_slot_base", &mut out);
            layout.alias("pv_slot_top", &mut out);
        }
        slot_stack(&mut out, split.is_some());
    }
    out.push_str("#ifdef __clang__\n#pragma clang diagnostic pop\n#endif\n");
    if p.uses_threads() {
        out.push_str(THREADS);
    }
    if p.uses_waits() {
        out.push_str(WAITS);
    }
    target_assertions(p, "_Static_assert", &mut out);
    let runtime = split.as_ref().map(|_| std::mem::take(&mut out));
    for i in 0..p.structs.len() {
        if p.types
            .iter()
            .position(|t| *t == Type::Struct(i))
            .is_some_and(|t| p.zero_sized(TypeId(t)))
        {
            continue;
        }
        let name = names::aggregate(p, false, i);
        writeln!(out, "typedef struct {name} {name};").unwrap();
    }
    for i in 0..p.enums.len() {
        let name = names::aggregate(p, true, i);
        writeln!(out, "typedef struct {name} {name};").unwrap();
    }
    for i in 0..p.types.len() {
        if direct_type(p, TypeId(i)).is_some() {
            continue;
        }
        if let Type::FnPtr(args, ret) = &p.types[i] {
            let args = args
                .iter()
                .filter(|(_, t)| !p.zero_sized(*t))
                .map(|(m, t)| {
                    format!(
                        "{}{}",
                        c_type(p, *t),
                        if *m == Mode::Value { "" } else { " *" }
                    )
                })
                .collect::<Vec<_>>();
            writeln!(
                out,
                "typedef {} (*{})({});",
                c_type(p, *ret),
                c_type(p, TypeId(i)),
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
            c_type(p, TypeId(i))
        )
        .unwrap();
    }
    let layouts = proverb_codegen::native_layout::layouts(p)?;
    let mut state = vec![0; p.types.len()];
    for i in 0..p.types.len() {
        declaration(p, TypeId(i), None, &layouts, &mut state, &mut out)?;
    }
    layout_assertions(p, &layouts, &mut out);
    foreign::enum_aliases(p, &mut out);
    foreign::type_aliases(p, &mut out);
    foreign::published_aliases(p, &mut out);
    for id in prepared.emitted_functions() {
        let f = &p.functions[id];
        let name = c_function(p, id);
        let locals = (split.is_some() && f.body.is_some()).then(|| names::locals(p, f));
        let params = locals
            .as_deref()
            .map_or(ParamNames::Omit, ParamNames::Source);
        let proto = prototype(p, f, &name, params);
        if let Some(layout) = &mut split {
            let prefix = layout.prefix(id);
            if layout.external[id] {
                layout.alias(&name, &mut out);
            }
            let module = layout.files.get_mut(&layout.homes[id]).unwrap();
            let prototypes = if layout.external[id] {
                &mut module.interface
            } else {
                &mut module.private
            };
            writeln!(prototypes, "{prefix}{proto};").unwrap();
        } else {
            writeln!(out, "static inline {proto};").unwrap();
        }
    }
    // Functions' bodies name statics, and the data of a static those whose
    // addresses it holds, only in this file: what none of them names is left
    // out.
    let mut named = vec![false; p.statics.len()];
    let mut met = vec![];
    for (id, f) in p.functions.iter().enumerate() {
        if prepared.emits(id) {
            references(f, |r| {
                if let Reference::Static(i) = r {
                    met.push(i);
                }
            });
        }
    }
    while let Some(i) = met.pop() {
        if !std::mem::replace(&mut named[i], true) {
            met.extend(p.statics[i].init.iter().filter_map(|o| match *o {
                Operand::Address(id) => Some(id),
                _ => None,
            }));
        }
    }
    let written = |i: usize| named[i] && prepared.emits_static(i) && !p.zero_sized(p.statics[i].ty);
    let fixed = |s| if p.writes_static(s) { "" } else { "const " };
    if p.uses_threads() {
        thread_entries(p, &mut out);
    }
    // After the prototypes: a member table holds function addresses. A static
    // can also hold those of statics that follow it.
    let mut data = String::new();
    if split.is_some() && p.uses_slot_stack() {
        data.push_str(
            "PV_PRIVATE PV_THREAD_LOCAL unsigned char *pv_slot_base;\nPV_PRIVATE PV_THREAD_LOCAL uint64_t pv_slot_top;\n",
        );
    }
    for (i, s) in p.statics.iter().enumerate().filter(|(i, _)| written(*i)) {
        let name = names::data(p, i);
        let storage = if let Some(layout) = &split {
            layout.alias(&name, &mut out);
            "extern PV_PRIVATE"
        } else {
            "static"
        };
        writeln!(out, "{storage} {}{} {name};", fixed(s), c_type(p, s.ty)).unwrap();
    }
    for (i, s) in p.statics.iter().enumerate() {
        if !written(i) {
            continue;
        }
        let constant = |o: &Operand, ty: TypeId| -> Result<String> {
            Ok(match *o {
                Operand::U32(n) => format!("UINT32_C({n})"),
                Operand::Integer { bits: 128, .. } => {
                    return Err("a 128-bit static initializer is not supported".into());
                }
                Operand::Integer { .. } => emit::constant(o),
                Operand::Bool(b) => b.to_string(),
                Operand::Char(n) => format!("UINT32_C({n})"),
                Operand::Function(id) => format!("(({})&{})", c_type(p, ty), c_function(p, id)),
                Operand::Address(i) if p.zero_sized(p.statics[i].ty) => "PV_NO_BYTES".into(),
                Operand::Address(i) => {
                    let data = names::data(p, i);
                    match p.types[ty.0] {
                        Type::Slice(t) => format!("(({} *){data}.data)", c_type(p, t)),
                        _ => format!("(({})&{data})", c_type(p, ty)),
                    }
                }
                // A witness in a member table.
                Operand::SizeOf(t) | Operand::AlignOf(t) | Operand::OffsetOf(t, _) => {
                    emit::layout_word(p, o, t)
                }
                Operand::SpareOf(t, part) => emit::spare_word(&layouts, t, part),
                Operand::EnumOf(t, i) => emit::enum_word(p, &layouts, t, i),
                _ => unreachable!("verified static initializer"),
            })
        };
        let init = initializer(
            p,
            &layouts,
            s.ty,
            &mut s.init.iter(),
            &mut s.variants.iter(),
            &constant,
        )?
        .unwrap_or_else(|| "{0}".into());
        let ty = c_type(p, s.ty);
        let name = names::data(p, i);
        let storage = if split.is_some() {
            "PV_PRIVATE "
        } else {
            "static "
        };
        writeln!(data, "{storage}{}{ty} {name} = {init};", fixed(s)).unwrap();
    }
    if split.is_none() {
        out.push_str(&data);
    }
    // A borrowed argument may point into an object of another effective
    // type. Emit a reader only for types actually loaded through a loan.
    let readers: Vec<_> = (0..p.types.len()).map(|_| AtomicBool::new(false)).collect();
    let stores = AtomicBool::new(false);
    let mut views = false;
    foreign::addresses(prepared, split.as_ref(), &mut views, &mut out);
    let bodies = map_items(p.functions.len(), options.threads, |id| {
        let f = &p.functions[id];
        if !prepared.emits(id) {
            return Ok(String::new());
        }
        let prefix = split.as_ref().map_or("static inline ", |s| s.prefix(id));
        if f.body.is_some() {
            Ok(emit::function(p, &layouts, id, prefix, &readers, &stores))
        } else if let Some(address) = f.through() {
            if has_wide_integer && signature_uses_wide_integer(p, f) {
                return Err(format!(
                    "{}: a C function cannot use a private 128-bit integer representation",
                    f.name
                ));
            }
            Ok(through(p, id, address, prefix))
        } else {
            let binding = options
                .bindings
                .get(&f.name)
                .ok_or_else(|| format!("{}: no trusted runtime binding was supplied", f.name))?;
            trusted(p, id, binding, has_wide_integer, prefix)
        }
    });
    if stores.into_inner() {
        // Ubuntu GCC 13.3 at -O2 loses updates through projections of
        // returned pointer pairs when the store uses fortified memcpy
        // (source-runs/tuple-of-places). Character accesses are valid
        // for every effective type. The source is a disjoint local.
        // With GCC or Clang a program of scalar stores alone never calls it.
        out.push_str(
            "static inline PV_UNUSED void pv_store_bytes(void *dst, const void *src, size_t n) {\n\
              \x20 unsigned char *d = dst; const unsigned char *s = src;\n\
              \x20 for (size_t i = 0; i < n; ++i) d[i] = s[i];\n\
             }\n",
        );
        // GCC cannot vectorize a word loop containing the byte loop.
        // Put may_alias on a typedef. On a cast alone GCC and Clang can
        // still reuse a stale load after writing a different integer type.
        out.push_str(
            "#if defined(__GNUC__) || defined(__clang__)\n\
             #define pv_store_scalar(T, dst, src) do { typedef T pv_alias_t __attribute__((__may_alias__)); *(pv_alias_t *)(dst) = (src); } while (0)\n\
             #else\n\
             #define pv_store_scalar(T, dst, src) pv_store_bytes((dst), &(src), sizeof(src))\n\
             #endif\n",
        );
    }
    for (i, used) in readers.into_iter().enumerate() {
        if used.into_inner() {
            let t = c_type(p, TypeId(i));
            writeln!(out, "static inline {t} pv_read{i}(const void *p) {{ {t} x; memcpy(&x, p, sizeof x); return x; }}").unwrap();
        }
    }
    if let Some(mut layout) = split {
        for (id, body) in bodies.into_iter().enumerate() {
            let body = body?;
            if !prepared.emits(id) {
                continue;
            }
            let module = layout.files.get_mut(&layout.homes[id]).unwrap();
            sources.comment(&p.functions[id], &mut module.bodies);
            module.bodies.push_str(&body);
            foreign::definition(prepared, id, true, &mut views, &mut out, &mut module.bodies);
            foreign::export_prototype(p, id, &mut module.interface);
            module.bodies.push('\n');
        }
        return Ok(layout.finish(runtime.unwrap(), out, data));
    }
    for (id, body) in bodies.into_iter().enumerate() {
        if prepared.emits(id) {
            sources.comment(&p.functions[id], &mut out);
        }
        out.push_str(&body?);
    }
    for id in prepared.emitted_functions() {
        let mut wrapper = String::new();
        foreign::definition(prepared, id, false, &mut views, &mut out, &mut wrapper);
        out.push_str(&wrapper);
    }
    Ok(std::collections::BTreeMap::from([(
        "program.c".into(),
        namespace_types(p, &out),
    )]))
}

/// The C initializer of a static's value of type `t`, from the scalars and
/// the variants that are left, or `None` where it has no part to name: C sets
/// the parts that an initializer does not name to zero.
fn initializer(
    p: &Program,
    layouts: &[Layout],
    t: TypeId,
    scalars: &mut std::slice::Iter<'_, Operand>,
    variants: &mut std::slice::Iter<'_, usize>,
    constant: &impl Fn(&Operand, TypeId) -> Result<String>,
) -> Result<Option<String>> {
    let parts = match p.types[t.0] {
        Type::Array(t, n) => {
            let mut parts = vec![];
            let mut whole = true;
            for i in 0..n {
                match initializer(p, layouts, t, scalars, variants, constant)? {
                    Some(value) if whole => parts.push(value),
                    Some(value) => parts.push(format!("[{i}] = {value}")),
                    None => whole = false,
                }
            }
            if parts.is_empty() {
                parts
            } else {
                vec![format!(".data = {{{}}}", parts.join(", "))]
            }
        }
        Type::Struct(id) => {
            let mut parts = vec![];
            for (i, f) in p.structs[id].fields.iter().enumerate() {
                // A part without bytes still has its scalars.
                let value = initializer(p, layouts, f.ty, scalars, variants, constant)?;
                if let Some(value) = value.filter(|_| !p.zero_sized(f.ty)) {
                    parts.push(format!(".{} = {value}", field_name(p, id, i)));
                }
            }
            parts
        }
        Type::Enum(id) => {
            let v = *variants.next().expect("a verified static initializer");
            let mut parts = vec![];
            if let Some(tag) = number(p, id, &layouts[t.0]) {
                parts = stored(p, id, v, tag);
            } else if p.enums[id].tag.is_some() {
                parts.push(format!(".tag = {}", names::tag(p, id, v)));
            }
            for (i, t) in p.enums[id].variants[v].fields.iter().enumerate() {
                let value = initializer(p, layouts, *t, scalars, variants, constant)?;
                if let Some(value) = value.filter(|_| !p.zero_sized(*t)) {
                    let member = names::variant(p, id, v);
                    parts.push(format!(".payload.{member}.f{i} = {value}"));
                }
            }
            parts
        }
        Type::Slice(_) => {
            let mut word = || scalars.next().expect("a verified static initializer");
            let data = constant(word(), t)?;
            let len = constant(word(), t)?;
            vec![format!(".data = {data}, .len = {len}")]
        }
        _ => {
            let scalar = scalars.next().expect("a verified static initializer");
            return constant(scalar, t).map(Some);
        }
    };
    Ok((!parts.is_empty()).then(|| format!("{{ {} }}", parts.join(", "))))
}

/// What an initializer writes for the number of variant `v`.
fn stored(p: &Program, id: usize, v: usize, tag: &Tag) -> Vec<String> {
    let member = names::variant(p, id, v);
    let writes = tag.writes(v).zip([".pv_n", ".pv_high"]);
    writes
        .map(|((_, bytes, n), part)| match part {
            ".pv_n" => format!(".payload.{member}{part} = {}", names::tag(p, id, v)),
            _ => format!(".payload.{member}{part} = UINT{}_C({n})", 8 * bytes),
        })
        .collect()
}

/// The part of the C value `out` of type `ty` at the end of a path of
/// fields and payloads.
fn within(p: &Program, mut out: String, mut ty: TypeId, path: &[Proj]) -> String {
    for &proj in path {
        out = match (proj, &p.types[ty.0]) {
            (Proj::Field(f), Type::Struct(s)) => format!("{out}.{}", field_name(p, *s, f)),
            (Proj::Payload { variant, field }, Type::Enum(id)) => {
                let member = names::variant(p, *id, variant);
                format!("({out}).payload.{member}.f{field}")
            }
            (Proj::Tag, _) => format!("({out}).tag"),
            _ => unreachable!("verified place"),
        };
        ty = p.project(ty, proj).expect("verified place");
    }
    out
}

/// Field spelling in an emitted struct, for host code using the internal ABI.
pub fn field_name(p: &Program, id: usize, field: usize) -> String {
    names::field(p, id, field)
}

const RUNTIME: &str = r#"/* Generated from checked Proverb core. Internal C11 representation. */
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#if defined(__GNUC__) || defined(__clang__)
# define PV_UNUSED __attribute__((unused))
#else
# define PV_UNUSED
#endif
#if !defined(_WIN32) && (defined(__GNUC__) || defined(__clang__))
# define PV_PRIVATE __attribute__((visibility("hidden")))
#else
# define PV_PRIVATE
#endif
typedef void pv_unit;
typedef void (*pv_foreign)(void);
#if defined(__clang__) || defined(__GNUC__)
# define PV_UNREACHABLE() __builtin_unreachable()
#elif defined(_MSC_VER)
# define PV_UNREACHABLE() __assume(0)
#else
# define PV_UNREACHABLE() do {} while (1)
#endif
#if defined(_MSC_VER) && !defined(__clang__)
# define PV_THREAD_LOCAL __declspec(thread)
#else
# define PV_THREAD_LOCAL _Thread_local
#endif
/* A declaration of the C symbol `name` under another name. */
#define PV_TEXT(x) #x
#define PV_TEXT_OF(x) PV_TEXT(x)
#define PV_SYMBOL(name) __asm__(PV_TEXT_OF(__USER_LABEL_PREFIX__) #name)
/* The address of a value with no bytes: a pointer is never null. */
#define PV_NO_BYTES ((void *)(UINTPTR_MAX / 2 + 1))
/* The pointer with the address `at`. The empty statement hides where the
   number came from: without it C compilers read a pointer made of the number
   of another pointer as that one, which may lead to other memory than the
   one that has the address now. */
static inline void *pv_pointer_at(uint64_t at) {
  uintptr_t p = (uintptr_t)at;
#if defined(__clang__) || defined(__GNUC__)
  __asm__("" : "+r"(p));
#endif
  return (void *)p;
}
/* The arithmetic library includes all operations of each width.
   Clang diagnoses even unused inline helpers in the main file. */
#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#endif
_Noreturn static inline void pv_abort(const char *reason) {
  fputs("proverb: ", stderr); fputs(reason, stderr); fputc('\n', stderr);
  abort();
}
/* Manipulate the pointer object's representation in native byte order.
   This also works on null and on tags outside the allocation. No C
   pointer arithmetic crosses an object boundary. */
static inline void *pv_pointer_tag(void *p, uintptr_t add, uintptr_t clear) {
  _Static_assert(sizeof p == sizeof add, "pointer tag word");
  unsigned char *bytes = (unsigned char *)&p;
  const unsigned char *set = (const unsigned char *)&add;
  const unsigned char *unset = (const unsigned char *)&clear;
  for (size_t i = 0; i < sizeof p; ++i) {
    bytes[i] = (unsigned char)((bytes[i] | set[i]) & ~unset[i]);
  }
  return p;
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

/// System threads. A thread's result is one pointer, and what stands for the
/// thread is its handle, which no system has as zero.
const THREADS: &str = r#"
#ifdef _WIN32
# include <windows.h>
# define PV_THREAD_RESULT DWORD WINAPI
/* A thread ends with a pointer, which is wider than its exit code. */
struct pv_thread { HANDLE handle; void *result; DWORD (WINAPI *run)(void *); void *job; };
static PV_THREAD_LOCAL struct pv_thread *pv_thread_self;
static DWORD pv_thread_end(const void *result) {
  memcpy(&pv_thread_self->result, result, sizeof(void *));
  return 0;
}
static DWORD WINAPI pv_thread_enter(void *at) {
  pv_thread_self = at;
  return pv_thread_self->run(pv_thread_self->job);
}
static void *pv_thread_start(DWORD (WINAPI *run)(void *), void *job) {
  struct pv_thread *thread = malloc(sizeof *thread);
  if (!thread) return NULL;
  thread->run = run;
  thread->job = job;
  thread->handle = CreateThread(NULL, 0, pv_thread_enter, thread, 0, NULL);
  if (!thread->handle) { free(thread); return NULL; }
  return thread;
}
static void *pv_thread_join(void *at) {
  struct pv_thread *thread = at;
  if (WaitForSingleObject(thread->handle, INFINITE)) pv_abort("a thread cannot be joined");
  void *result = thread->result;
  CloseHandle(thread->handle);
  free(thread);
  return result;
}
#else
# include <pthread.h>
# define PV_THREAD_RESULT void *
_Static_assert(sizeof(pthread_t) == sizeof(void *), "a thread's handle is one pointer");
static void *pv_thread_end(const void *result) {
  void *r;
  memcpy(&r, result, sizeof r);
  return r;
}
static void *pv_thread_start(void *(*run)(void *), void *job) {
  pthread_t thread;
  void *handle;
  if (pthread_create(&thread, NULL, run, job)) return NULL;
  memcpy(&handle, &thread, sizeof handle);
  return handle;
}
static void *pv_thread_join(void *handle) {
  pthread_t thread;
  void *result;
  memcpy(&thread, &handle, sizeof thread);
  if (pthread_join(thread, &result)) pv_abort("a thread cannot be joined");
  return result;
}
#endif
"#;

/// Waiting at an address. `pv_wait` may return without a cause, so a system
/// without such a wait lets other threads run instead.
const WAITS: &str = r#"
#if defined(__linux__)
# include <sys/syscall.h>
/* <unistd.h> hides this one from strict C. */
extern long syscall(long number, ...);
# ifndef SYS_futex
#  define SYS_futex SYS_futex_time64
# endif
static void pv_wait(void *at, uint32_t old) {
  syscall(SYS_futex, at, 128 /* FUTEX_WAIT_PRIVATE */, old, NULL);
}
static void pv_wake(void *at, int all) {
  syscall(SYS_futex, at, 129 /* FUTEX_WAKE_PRIVATE */, all ? INT32_MAX : 1);
}
#elif defined(__APPLE__)
extern int __ulock_wait(uint32_t operation, void *at, uint64_t old, uint32_t timeout);
extern int __ulock_wake(uint32_t operation, void *at, uint64_t value);
static void pv_wait(void *at, uint32_t old) {
  __ulock_wait(1 /* UL_COMPARE_AND_WAIT */, at, old, 0);
}
static void pv_wake(void *at, int all) {
  __ulock_wake(all ? 0x101 /* .. | ULF_WAKE_ALL */ : 1, at, 0);
}
#elif defined(_WIN32) && !defined(__MINGW32__)
# include <windows.h>
# pragma comment(lib, "synchronization")
static void pv_wait(void *at, uint32_t old) { WaitOnAddress(at, &old, sizeof old, INFINITE); }
static void pv_wake(void *at, int all) {
  if (all) WakeByAddressAll(at); else WakeByAddressSingle(at);
}
#else
# ifdef _WIN32
#  include <windows.h>
#  define PV_LET_OTHERS_RUN() Sleep(0)
# else
#  include <sched.h>
#  define PV_LET_OTHERS_RUN() sched_yield()
# endif
static void pv_wait(void *at, uint32_t old) { (void)at; (void)old; PV_LET_OTHERS_RUN(); }
static void pv_wake(void *at, int all) { (void)at; (void)all; }
#endif
"#;

/// Atomic steps (`mach.atomic`) are the compiler's builtins. No step may see a
/// write that comes later (`mach.thread`), which C allows a step that reads
/// and is no acquire. After each of those stands `PV_READ_FIRST` with the
/// value read: the compiler moves no store across it, and where the CPU could
/// do a later store first, it branches on the value. x86 never does, so there
/// the fence is for the compiler alone and leaves the value unused, which
/// lets a count go up with `lock inc`. A target without such a form reads
/// with an acquire instead.
const ATOMICS: &str = r#"#if !defined(__clang__) && !defined(__GNUC__)
# error Proverb atomics need a compiler with the __atomic builtins
#elif defined(__x86_64__) || defined(__i386__)
# define PV_READ_FIRST(v) ((void)(v), __atomic_signal_fence(__ATOMIC_ACQUIRE))
#elif defined(__aarch64__)
# define PV_READ_FIRST(v) __asm__ __volatile__("cbnz %x0, 1f\n1:" : : "r"((uint64_t)(v)) : "memory")
#elif defined(__riscv) && __riscv_xlen == 64
# define PV_READ_FIRST(v) __asm__ __volatile__("bnez %0, 1f\n1:" : : "r"((uint64_t)(v)) : "memory")
#endif
#ifdef PV_READ_FIRST
# define PV_RELAXED __ATOMIC_RELAXED
# define PV_RELEASE __ATOMIC_RELEASE
#else
# define PV_READ_FIRST(v) ((void)0)
# define PV_RELAXED __ATOMIC_ACQUIRE
# define PV_RELEASE __ATOMIC_ACQ_REL
#endif
"#;

/// Shifts of 128-bit integers by a count clamped to at most 255, on top of
/// the raw shifts of `int128_*.c`, which need a count below 128; the same
/// meaning as the narrow ones in `integer_helpers`.
const WIDE_SHIFTS: &str = r#"static inline pv_u128 pv_shr_u128(pv_u128 a, uint32_t b) { return b >= 128 ? pv_from_bits_u128(0, 0) : pv_rawshr_u128(a, b); }
static inline pv_i128 pv_shr_i128(pv_i128 a, uint32_t b) { return pv_rawshr_i128(a, b >= 128 ? 127 : b); }
static inline pv_u128 pv_shl_w_u128(pv_u128 a, uint32_t b) { return b >= 128 ? pv_from_bits_u128(0, 0) : pv_rawshl_u128(a, b); }
static inline pv_i128 pv_shl_w_i128(pv_i128 a, uint32_t b) { return b >= 128 ? pv_from_bits_i128(0, 0) : pv_rawshl_i128(a, b); }
static inline pv_u128 pv_shl_p_u128(pv_u128 a, uint32_t b) { return pv_shl_w_u128(a, b); }
static inline pv_i128 pv_shl_p_i128(pv_i128 a, uint32_t b) { return pv_shl_w_i128(a, b); }
static inline bool pv_shl_o_u128(pv_u128 a, uint32_t b) {
    if (pv_eq_u128(a, pv_from_bits_u128(0, 0))) return false;
    return b >= 128 || !pv_eq_u128(pv_rawshr_u128(pv_rawshl_u128(a, b), b), a);
}
static inline bool pv_shl_o_i128(pv_i128 a, uint32_t b) {
    if (pv_eq_i128(a, pv_from_bits_i128(0, 0))) return false;
    return b >= 128 || !pv_eq_i128(pv_rawshr_i128(pv_rawshl_i128(a, b), b), a);
}
static inline pv_u128 pv_shl_u128(pv_u128 a, uint32_t b) {
    if (pv_shl_o_u128(a, b)) pv_abort("integer shift overflow");
    return pv_shl_w_u128(a, b);
}
static inline pv_i128 pv_shl_i128(pv_i128 a, uint32_t b) {
    if (pv_shl_o_i128(a, b)) pv_abort("integer shift overflow");
    return pv_shl_w_i128(a, b);
}
/* A 128-bit shift count, clamped to 255 like every other count. */
static inline uint32_t pv_count_u128(pv_u128 b) {
    return pv_u128_hi(b) != 0 || pv_u128_lo(b) > 255 ? 255 : (uint32_t)pv_u128_lo(b);
}
static inline uint32_t pv_count_i128(pv_i128 b) {
    if (pv_u128_hi(pv_i128_bits(b)) >> 63) pv_abort("negative shift count");
    return pv_count_u128(pv_i128_bits(b));
}
"#;

/// Complement and negation of 128-bit integers, over the bits of
/// `int128_*.c` so that both representations share them.
const WIDE_UNARY: &str = r#"static inline pv_u128 pv_wide_not_bits(pv_u128 a) { return pv_from_bits_u128(~pv_u128_hi(a), ~pv_u128_lo(a)); }
static inline pv_u128 pv_wide_negate_bits(pv_u128 a) {
    uint64_t lo = pv_u128_lo(a);
    return pv_from_bits_u128(~pv_u128_hi(a) + (lo == 0), UINT64_C(0) - lo);
}
static inline pv_u128 pv_not_u128(pv_u128 a) { return pv_wide_not_bits(a); }
static inline pv_i128 pv_not_i128(pv_i128 a) {
    pv_u128 r = pv_wide_not_bits(pv_i128_bits(a));
    return pv_from_bits_i128(pv_u128_hi(r), pv_u128_lo(r));
}
static inline bool pv_neg_o_i128(pv_i128 a) {
    pv_u128 b = pv_i128_bits(a);
    return pv_u128_hi(b) == (UINT64_C(1) << 63) && pv_u128_lo(b) == 0;
}
static inline pv_i128 pv_neg_w_i128(pv_i128 a) {
    pv_u128 r = pv_wide_negate_bits(pv_i128_bits(a));
    return pv_from_bits_i128(pv_u128_hi(r), pv_u128_lo(r));
}
static inline pv_i128 pv_neg_p_i128(pv_i128 a) { return pv_neg_w_i128(a); }
static inline pv_i128 pv_neg_i128(pv_i128 a) {
    if (pv_neg_o_i128(a)) pv_abort("integer negation overflow");
    return pv_neg_w_i128(a);
}
"#;

/// Conversions between integer types of which at least one is 128 bits
/// wide, over the source's two's complement words `hi` and `lo`: the
/// wrapping result keeps the low bits, and the exact value fits a narrower
/// type when `hi` is the extension of `lo` and `lo` is in its range.
fn wide_conversions(p: &Program, out: &mut String) {
    let mut pairs = std::collections::BTreeSet::new();
    for f in &p.functions {
        for st in &f.statements {
            if let Stmt::Assign(_, Value::Convert(_, o, to)) = st {
                let from = match *o {
                    Operand::Read(ref place) => integer_tag(&p.types[p.place_ty(f, place).0]),
                    Operand::U32(_) => integer_tag(&Type::U32),
                    Operand::Integer { bits, signed, .. } => {
                        integer_tag(&Type::Integer { bits, signed })
                    }
                    _ => None,
                };
                if let (Some(a), Some(b)) = (from, integer_tag(&p.types[to.0]))
                    && (a.0 == 128 || b.0 == 128)
                {
                    pairs.insert((a, b));
                }
            }
        }
    }
    let c_ty = |bits: u32, signed: bool| {
        if bits == 128 {
            format!("pv_{}128", if signed { "i" } else { "u" })
        } else {
            format!("{}int{bits}_t", if signed { "" } else { "u" })
        }
    };
    for ((fb, fs), (tb, ts)) in pairs {
        let (from, to) = (c_ty(fb, fs), c_ty(tb, ts));
        let (ft, tt) = (
            format!("{}{fb}", if fs { "i" } else { "u" }),
            format!("{}{tb}", if ts { "i" } else { "u" }),
        );
        let words = if fb == 128 {
            let bits = if fs { "pv_i128_bits(a)" } else { "a" };
            format!("pv_u128 x = {bits}; uint64_t hi = pv_u128_hi(x), lo = pv_u128_lo(x);")
        } else if fs {
            "uint64_t lo = (uint64_t)a, hi = a < 0 ? UINT64_MAX : 0;".to_string()
        } else {
            "uint64_t lo = (uint64_t)a, hi = 0;".to_string()
        };
        let wrap = if tb == 128 {
            format!("pv_from_bits_{tt}(hi, lo)")
        } else if ts {
            format!("pv_decode_i{tb}((uint{tb}_t)lo)")
        } else {
            format!("({to})lo")
        };
        // Whether the exact value of `a` does not fit `to`.
        let negative = if fs { "(hi >> 63) != 0" } else { "false" };
        let overflows = match (tb, ts) {
            (128, false) => negative.to_string(),
            (128, true) if !fs && fb == 128 => "(hi >> 63) != 0".to_string(),
            (128, true) => "false".to_string(),
            (_, true) => {
                let big = if fs { "false" } else { "(hi >> 63) != 0" };
                let range = if tb == 64 {
                    String::new()
                } else {
                    format!(" || (int64_t)lo < INT{tb}_MIN || (int64_t)lo > INT{tb}_MAX")
                };
                format!("{big} || hi != ((int64_t)lo < 0 ? UINT64_MAX : 0){range}")
            }
            (_, false) => {
                let range = if tb == 64 {
                    String::new()
                } else {
                    format!(" || lo > UINT{tb}_MAX")
                };
                format!("hi != 0{range}")
            }
        };
        writeln!(
            out,
            "static inline bool pv_conv_o_{ft}_{tt}({from} a) {{ {words} (void)hi; (void)lo; return {overflows}; }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {to} pv_conv_w_{ft}_{tt}({from} a) {{ {words} (void)hi; (void)lo; return {wrap}; }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {to} pv_conv_p_{ft}_{tt}({from} a) {{ return pv_conv_w_{ft}_{tt}(a); }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {to} pv_conv_{ft}_{tt}({from} a) {{ if (pv_conv_o_{ft}_{tt}(a)) pv_abort(\"integer conversion overflow\"); return pv_conv_w_{ft}_{tt}(a); }}"
        )
        .unwrap();
    }
}

/// The C helper suffix of an integer type: `u32`, `i64`, ...; `U32` is
/// `u32`.
pub(crate) fn integer_tag(t: &Type) -> Option<(u32, bool)> {
    match *t {
        Type::U32 => Some((32, false)),
        Type::Integer { bits, signed } => Some((bits, signed)),
        _ => None,
    }
}

/// C11 helpers avoid signed overflow, negative shifts and integer-promotion UB.
///
/// For each integer type of at most 64 bits: `pv_<op>_<tag>` is the checked
/// operation, `pv_<op>_w_<tag>` the wrapping one and `pv_<op>_p_<tag>` the
/// proved one (`issues/ir-primitive-modes.md`); `pv_conv[_w|_p]_<from>_<to>`
/// converts between two of them.
fn integer_helpers(p: &Program, out: &mut String) {
    let mut kinds = std::collections::BTreeSet::new();
    for t in &p.types {
        if let Some((bits, signed)) = integer_tag(t)
            && bits <= 64
        {
            kinds.insert((bits, signed));
        }
    }
    for bits in [8, 16, 32, 64] {
        if !kinds.iter().any(|k| k.0 == bits) {
            continue;
        }
        let u = format!("uint{bits}_t");
        let i = format!("int{bits}_t");
        writeln!(out, "static inline {i} pv_decode_i{bits}({u} x) {{ return x <= INT{bits}_MAX ? ({i})x : ({i})(-1 - ({i})(UINT{bits}_MAX - x)); }}").unwrap();
    }
    for &(bits, signed) in &kinds {
        let u = format!("uint{bits}_t");
        let i = format!("int{bits}_t");
        let prefix = if signed { "i" } else { "u" };
        let ty = if signed { &i } else { &u };
        let tag = format!("{prefix}{bits}");
        let decode = |x: &str| {
            if signed {
                format!("pv_decode_i{bits}(({u})({x}))")
            } else {
                format!("({u})({x})")
            }
        };
        let zero = "if (b == 0) pv_abort(\"integer division by zero\"); ";
        let min_neg = format!("a == INT{bits}_MIN && b == -1");
        // Overflow flags: whether the exact result does not fit. The checked
        // operation aborts on its flag.
        let mul_magnitudes = "uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0);";
        for (op, body) in [
            (
                "add",
                if signed {
                    format!(
                        "return (b > 0 && a > INT{bits}_MAX - b) || (b < 0 && a < INT{bits}_MIN - b);"
                    )
                } else {
                    format!("return (uint64_t)b > (uint64_t)UINT{bits}_MAX - a;")
                },
            ),
            (
                "sub",
                if signed {
                    format!(
                        "return (b < 0 && a > INT{bits}_MAX + b) || (b > 0 && a < INT{bits}_MIN + b);"
                    )
                } else {
                    "return a < b;".to_string()
                },
            ),
            (
                "mul",
                if signed {
                    format!(
                        "{mul_magnitudes} uint64_t limit = (uint64_t)INT{bits}_MAX + (uint64_t)neg; return y && x > limit / y;"
                    )
                } else {
                    format!("return b && (uint64_t)a > (uint64_t)UINT{bits}_MAX / b;")
                },
            ),
        ] {
            writeln!(
                out,
                "static inline bool pv_{op}_o_{tag}({ty} a, {ty} b) {{ {body} }}"
            )
            .unwrap();
        }
        for op in ["add", "sub", "mul", "div", "mod", "band", "bor", "bxor"] {
            let rhs = ty;
            let body = match op {
                "add" if signed => format!(
                    "if (pv_add_o_{tag}(a, b)) pv_abort(\"integer addition overflow\"); return ({ty})(a + b);"
                ),
                "sub" if signed => format!(
                    "if (pv_sub_o_{tag}(a, b)) pv_abort(\"integer subtraction overflow\"); return ({ty})(a - b);"
                ),
                "add" => format!(
                    "if (pv_add_o_{tag}(a, b)) pv_abort(\"integer addition overflow\"); return ({ty})((uint64_t)a + b);"
                ),
                "sub" => format!(
                    "if (pv_sub_o_{tag}(a, b)) pv_abort(\"integer subtraction overflow\"); return ({ty})(a - b);"
                ),
                "mul" if signed => format!(
                    "if (pv_mul_o_{tag}(a, b)) pv_abort(\"integer multiplication overflow\"); {mul_magnitudes} return pv_decode_i{bits}(({u})(neg ? UINT64_C(0) - x*y : x*y));"
                ),
                "mul" => format!(
                    "if (pv_mul_o_{tag}(a, b)) pv_abort(\"integer multiplication overflow\"); return ({ty})((uint64_t)a * b);"
                ),
                "div" if signed => format!(
                    "{zero}if ({min_neg}) pv_abort(\"integer division overflow\"); return ({ty})(a / b);"
                ),
                "div" => format!("{zero}return ({ty})(a / b);"),
                // `MIN % -1` is 0; C leaves it undefined.
                "mod" if signed => format!("{zero}return b == -1 ? 0 : ({ty})(a % b);"),
                "mod" => format!("{zero}return ({ty})(a % b);"),
                _ => {
                    let op = match op {
                        "band" => "&",
                        "bor" => "|",
                        _ => "^",
                    };
                    format!("return {};", decode(&format!("({u})a {op} ({u})b")))
                }
            };
            writeln!(
                out,
                "static inline {ty} pv_{op}_{tag}({ty} a, {rhs} b) {{ {body} }}"
            )
            .unwrap();
        }
        // Shifts by a count `b` already clamped to at most 255
        // (`pv_count_*`): `>>` is floor division by `2^b` and never aborts;
        // wrapping `<<` is `a * 2^b` modulo `2^bits`; checked `<<` aborts
        // unless `a * 2^b` fits; proved `<<` is the wrapping one, which is
        // exact on the inputs Core allows it.
        let shr = if signed {
            format!(
                "if (b >= {bits}) return a < 0 ? -1 : 0; return a < 0 ? ({ty})(-1 - ({ty})((uint64_t)(-(a + 1)) >> b)) : ({ty})((uint64_t)a >> b);"
            )
        } else {
            format!("if (b >= {bits}) return 0; return ({ty})(a >> b);")
        };
        writeln!(
            out,
            "static inline {ty} pv_shr_{tag}({ty} a, uint32_t b) {{ {shr} }}"
        )
        .unwrap();
        let shl_w = decode(&format!("(uint64_t)({u})a << b"));
        for suffix in ["_w", "_p"] {
            writeln!(
                out,
                "static inline {ty} pv_shl{suffix}_{tag}({ty} a, uint32_t b) {{ if (b >= {bits}) return 0; return {shl_w}; }}"
            )
            .unwrap();
        }
        writeln!(
            out,
            "static inline bool pv_shl_o_{tag}({ty} a, uint32_t b) {{ return a != 0 && (b >= {bits} || pv_shr_{tag}(pv_shl_w_{tag}(a, b), b) != a); }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {ty} pv_shl_{tag}({ty} a, uint32_t b) {{ if (pv_shl_o_{tag}(a, b)) pv_abort(\"integer shift overflow\"); return pv_shl_w_{tag}(a, b); }}"
        )
        .unwrap();
        // A shift count, clamped to 255: past the widest type, every count
        // shifts the same. A negative count aborts.
        let count = match (signed, bits) {
            (false, 8) => "return b;".to_string(),
            (false, _) => "return b > 255 ? 255 : (uint32_t)b;".to_string(),
            (true, 8) => {
                "if (b < 0) pv_abort(\"negative shift count\"); return (uint32_t)b;".to_string()
            }
            (true, _) => {
                "if (b < 0) pv_abort(\"negative shift count\"); return b > 255 ? 255 : (uint32_t)b;"
                    .to_string()
            }
        };
        writeln!(
            out,
            "static inline uint32_t pv_count_{tag}({ty} b) {{ {count} }}"
        )
        .unwrap();
        // Bit counts (`ops.int.bit-methods`), on unsigned values only.
        if !signed {
            writeln!(out, "static inline uint32_t pv_ones_{tag}({ty} x) {{ uint32_t n = 0; while (x) {{ n += (uint32_t)(x & 1u); x = ({ty})(x >> 1); }} return n; }}").unwrap();
            writeln!(out, "static inline uint32_t pv_lz_{tag}({ty} x) {{ uint32_t n = {bits}; while (x) {{ n--; x = ({ty})(x >> 1); }} return n; }}").unwrap();
            writeln!(out, "static inline uint32_t pv_tz_{tag}({ty} x) {{ if (!x) return {bits}; uint32_t n = 0; while (!(x & 1u)) {{ n++; x = ({ty})(x >> 1); }} return n; }}").unwrap();
        }
        // Wrapping: the result modulo 2^bits; a division by zero aborts.
        for (op, c) in [("add", "+"), ("sub", "-"), ("mul", "*")] {
            let body = decode(&format!("(uint64_t)({u})a {c} (uint64_t)({u})b"));
            writeln!(
                out,
                "static inline {ty} pv_{op}_w_{tag}({ty} a, {ty} b) {{ return {body}; }}"
            )
            .unwrap();
        }
        let (div_w, mod_w) = if signed {
            (
                format!("{zero}return {min_neg} ? a : ({ty})(a / b);"),
                format!("{zero}return b == -1 ? 0 : ({ty})(a % b);"),
            )
        } else {
            (
                format!("{zero}return ({ty})(a / b);"),
                format!("{zero}return ({ty})(a % b);"),
            )
        };
        writeln!(
            out,
            "static inline {ty} pv_div_w_{tag}({ty} a, {ty} b) {{ {div_w} }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {ty} pv_mod_w_{tag}({ty} a, {ty} b) {{ {mod_w} }}"
        )
        .unwrap();
        // Proved: Core proved the checked operation does not abort. The
        // arithmetic is done unsigned so that C's promotions add no UB.
        for (op, c) in [("add", "+"), ("sub", "-"), ("mul", "*")] {
            let body = decode(&format!("(uint64_t)({u})a {c} (uint64_t)({u})b"));
            writeln!(
                out,
                "static inline {ty} pv_{op}_p_{tag}({ty} a, {ty} b) {{ return {body}; }}"
            )
            .unwrap();
        }
        writeln!(
            out,
            "static inline {ty} pv_div_p_{tag}({ty} a, {ty} b) {{ return ({ty})(a / b); }}"
        )
        .unwrap();
        let mod_p = if signed {
            format!("return b == -1 ? 0 : ({ty})(a % b);")
        } else {
            format!("return ({ty})(a % b);")
        };
        writeln!(
            out,
            "static inline {ty} pv_mod_p_{tag}({ty} a, {ty} b) {{ {mod_p} }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {ty} pv_not_{tag}({ty} a) {{ return {}; }}",
            decode(&format!("~({u})a"))
        )
        .unwrap();
        if signed {
            writeln!(
                out,
                "static inline bool pv_neg_o_{tag}({ty} a) {{ return a == INT{bits}_MIN; }}"
            )
            .unwrap();
            writeln!(out, "static inline {ty} pv_neg_{tag}({ty} a) {{ if (pv_neg_o_{tag}(a)) pv_abort(\"integer negation overflow\"); return ({ty})-a; }}").unwrap();
            let wrap = decode(&format!("UINT64_C(0) - (uint64_t)({u})a"));
            writeln!(
                out,
                "static inline {ty} pv_neg_w_{tag}({ty} a) {{ return {wrap}; }}"
            )
            .unwrap();
            writeln!(
                out,
                "static inline {ty} pv_neg_p_{tag}({ty} a) {{ return {wrap}; }}"
            )
            .unwrap();
        }
    }
    // Conversions, for each pair of integer types a conversion uses.
    let mut pairs = std::collections::BTreeSet::new();
    for f in &p.functions {
        for st in &f.statements {
            if let Stmt::Assign(_, Value::Convert(_, o, to)) = st {
                let from = match *o {
                    Operand::Read(ref place) => integer_tag(&p.types[p.place_ty(f, place).0]),
                    Operand::U32(_) => integer_tag(&Type::U32),
                    Operand::Integer { bits, signed, .. } => {
                        integer_tag(&Type::Integer { bits, signed })
                    }
                    _ => None,
                };
                if let (Some(a), Some(b)) = (from, integer_tag(&p.types[to.0]))
                    && a.0 <= 64
                    && b.0 <= 64
                {
                    pairs.insert((a, b));
                }
            }
        }
    }
    for ((fb, fs), (tb, ts)) in pairs {
        let from = format!("{}int{fb}_t", if fs { "" } else { "u" });
        let to = format!("{}int{tb}_t", if ts { "" } else { "u" });
        let (ft, tt) = (
            format!("{}{fb}", if fs { "i" } else { "u" }),
            format!("{}{tb}", if ts { "i" } else { "u" }),
        );
        let wrap = if ts {
            format!("pv_decode_i{tb}((uint{tb}_t)(uint64_t)a)")
        } else {
            format!("({to})(uint64_t)a")
        };
        // Test only the bounds the source's range can cross; C rejects a
        // comparison that is always true.
        let max = |bits: u32, signed: bool| -> u128 {
            if signed {
                (1u128 << (bits - 1)) - 1
            } else {
                (1u128 << bits) - 1
            }
        };
        let mut tests = vec![];
        if fs && (!ts || tb < fb) {
            tests.push(if ts {
                format!("a < INT{tb}_MIN")
            } else {
                "a < 0".into()
            });
        }
        if max(fb, fs) > max(tb, ts) {
            let limit = if ts {
                format!("INT{tb}_MAX")
            } else {
                format!("UINT{tb}_MAX")
            };
            tests.push(if fs {
                format!("a > 0 && (uint64_t)a > (uint64_t){limit}")
            } else {
                format!("(uint64_t)a > (uint64_t){limit}")
            });
        }
        let overflows = if tests.is_empty() {
            "false".to_string()
        } else {
            format!("({})", tests.join(") || ("))
        };
        writeln!(
            out,
            "static inline bool pv_conv_o_{ft}_{tt}({from} a) {{ (void)a; return {overflows}; }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {to} pv_conv_{ft}_{tt}({from} a) {{ if (pv_conv_o_{ft}_{tt}(a)) pv_abort(\"integer conversion overflow\"); return ({to})a; }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {to} pv_conv_w_{ft}_{tt}({from} a) {{ return {wrap}; }}"
        )
        .unwrap();
        writeln!(
            out,
            "static inline {to} pv_conv_p_{ft}_{tt}({from} a) {{ return {wrap}; }}"
        )
        .unwrap();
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
    let p = prepared.program();
    let f = &p.functions[id];
    out.push_str("\nint main(void) {\n");
    if prepared.program().types[f.result.0] == Type::Unit {
        writeln!(out, "  (void){}();\n  return 0;", c_function(p, id)).unwrap();
    } else {
        // The initial host launcher exposes POSIX's low-eight-bit exit status.
        writeln!(
            out,
            "  return (int)({}() & UINT32_C(255));",
            c_function(p, id)
        )
        .unwrap();
    }
    out.push_str("}\n");
    Ok(out)
}

/// A C translation unit may be compiled later, so check the assumptions there.
/// `assert` is the name of the static assertion: C++ reads the header and knows
/// only `static_assert`, which C gets from `<assert.h>`.
pub(crate) fn target_assertions(p: &Program, assert: &str, out: &mut String) {
    if let Some(t) = p.target {
        writeln!(
            out,
            "#include <limits.h>\n{assert}(CHAR_BIT == 8, \"Proverb requires 8-bit bytes\");\n{assert}(sizeof(void *) * CHAR_BIT == {}, \"Proverb target pointer width mismatch\");",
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

/// The C compiler lays out the program's types; a shared generic body
/// computes offsets by the backends' layout rule
/// (`proverb_codegen::native_layout`), and proofs know every type's size by
/// it (`mach.value.size`). A proof leaves no trace here, so every type of the
/// program is checked to agree, where the C is compiled.
fn layout_assertions(p: &Program, layouts: &[Layout], out: &mut String) {
    for (i, l) in layouts.iter().enumerate() {
        if !p.zero_sized(TypeId(i)) {
            let t = c_type(p, TypeId(i));
            writeln!(
                out,
                "_Static_assert(sizeof({t}) == {} && _Alignof({t}) == {}, \"Proverb layout rule mismatch\");",
                l.size, l.align
            )
            .unwrap();
        }
    }
}

/// The slot stack (W5 of issues/witness-table-dictionaries.md): one region
/// for each thread, made when the thread first uses it, and its top, an
/// offset. A thread that the program started frees its own.
fn slot_stack(out: &mut String, split: bool) {
    let storage = if split { "extern PV_PRIVATE" } else { "static" };
    writeln!(
        out,
        "{storage} PV_THREAD_LOCAL unsigned char *pv_slot_base;
{storage} PV_THREAD_LOCAL uint64_t pv_slot_top;
static inline uint64_t pv_slot_mark(void) {{
  if (!pv_slot_base && !(pv_slot_base = malloc({bytes}))) pv_abort(\"allocation failed\");
  return pv_slot_top;
}}
static inline void *pv_slot(uint64_t size, uint64_t align) {{
  uint64_t base = (uintptr_t)pv_slot_base;
  uint64_t at = ((base + pv_slot_top + align - 1) & ~(align - 1)) - base;
  if (at > {bytes} || size > {bytes} - at) pv_abort(\"slot stack overflow\");
  pv_slot_top = at + size;
  return pv_slot_base + at;
}}",
        bytes = proverb_erase::SLOT_STACK_BYTES,
    )
    .unwrap();
}

/// What a thread runs, for each type of function that one is started with:
/// the function, with the pointer it was started with.
fn thread_entries(p: &Program, out: &mut String) {
    let mut types = BTreeSet::new();
    for f in &p.functions {
        for s in &f.statements {
            if let Stmt::Assign(_, Value::StartThread(Operand::Read(run), _)) = s {
                types.insert(p.place_ty(f, run).0);
            }
        }
    }
    let ends = match p.uses_slot_stack() {
        true => "  free(pv_slot_base);\n",
        false => "",
    };
    for t in types {
        let Type::FnPtr(ref params, result) = p.types[t] else {
            unreachable!("verified thread")
        };
        let (run, arg, ret) = (
            c_type(p, TypeId(t)),
            c_type(p, params[0].1),
            c_type(p, result),
        );
        writeln!(
            out,
            "struct pv_job{0} {{ {run} run; {arg} arg; }};
static PV_THREAD_RESULT pv_enter{0}(void *at) {{
  struct pv_job{0} job = *(struct pv_job{0} *)at;
  free(at);
  {ret} r = job.run(job.arg);
{ends}  return pv_thread_end(&r);
}}
static void *pv_start{0}({run} run, void *arg) {{
  struct pv_job{0} *job = malloc(sizeof *job);
  if (!job) return NULL;
  job->run = run;
  memcpy(&job->arg, &arg, sizeof arg);
  void *thread = pv_thread_start(pv_enter{0}, job);
  if (!thread) free(job);
  return thread;
}}",
            t
        )
        .unwrap();
    }
}
