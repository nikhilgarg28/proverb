//! Foreign wrappers contain only ABI adaptation, never synthesized validation.
use super::*;
use proverb_codegen::{c_beside as beside, c_pointer as pointer};
use std::collections::BTreeSet;

fn abi_type(p: &Program, t: TypeId) -> String {
    match p.types[t.0] {
        Type::U32 | Type::Char => "uint32_t".into(),
        Type::Integer { bits, signed } => {
            format!("{}int{bits}_t", if signed { "" } else { "u" })
        }
        Type::Bool => "bool".into(),
        Type::ForeignFn => "pv_foreign".into(),
        Type::Unit => "void".into(),
        Type::Pointer(to) if crosses(p, to) => pointer(&abi_type(p, to), true),
        // C does not see what it points to
        Type::Pointer(_) => "void *".into(),
        Type::Enum(e) => match (&p.enums[e].linkage, p.enums[e].tag) {
            (Linkage::Export(n), _) => n.clone(),
            (_, Some(tag)) if !p.has_payload(e) => abi_type(p, tag),
            _ => c_type(p, t),
        },
        Type::Struct(s) => {
            if let Linkage::Export(n) = &p.structs[s].linkage {
                n.clone()
            } else {
                c_type(p, t)
            }
        }
        _ => unreachable!("core checked the foreign signature"),
    }
}
/// The C type that the header `declares`, where it differs from this one's.
pub(super) fn declared_type(p: &Program, t: TypeId, declares: &CType) -> String {
    match (&p.types[t.0], declares) {
        (Type::Integer { signed: true, .. }, CType::Size) => "ptrdiff_t".into(),
        (_, CType::Size) => "size_t".into(),
        (Type::Pointer(to), CType::Pointer(of)) => pointer(&declared_type(p, *to, of), true),
        (_, CType::Tag(name) | CType::Function(name)) => name.clone(),
        (_, CType::Object(name)) => format!("struct {name}"),
        (_, CType::Result(of)) => of.name.clone(),
        _ => abi_type(p, t),
    }
}
/// The type of the field `i` of the struct or enum `owner`.
pub(super) fn field_type(
    p: &Program,
    header: Option<&Header>,
    owner: &str,
    i: usize,
    t: TypeId,
) -> String {
    match header.and_then(|h| h.fields.get(owner)?.get(i)) {
        None | Some(CType::Plain) => c_type(p, t),
        Some(of) => declared_type(p, t, of),
    }
}
/// How the header defines an `extern enum` with payloads: as a struct of its tag
/// and a union, which has a member for each variant that has a payload. One
/// without payloads is its tag, which `type_aliases` names.
pub(super) fn tagged_enum(p: &Program, id: usize, header: &Header, out: &mut String) {
    let d = &p.enums[id];
    let (Some(tag), true) = (d.tag, p.has_payload(id)) else {
        return;
    };
    let name = names::aggregate(p, true, id);
    writeln!(
        out,
        "struct {name} {{\n  {} tag;\n  union {{",
        abi_type(p, tag)
    )
    .unwrap();
    let mut at = 0;
    for v in &d.variants {
        let fields: Vec<_> = v
            .fields
            .iter()
            .enumerate()
            .map(|(i, t)| field_type(p, Some(header), &d.name, at + i, *t))
            .collect();
        at += fields.len();
        let member = proverb_codegen::c_member(&v.name);
        match &fields[..] {
            [] => (),
            [one] => writeln!(out, "    {};", beside(one, &member)).unwrap(),
            _ => {
                out.push_str("    struct {");
                for (i, ty) in fields.iter().enumerate() {
                    write!(out, " {};", beside(ty, &format!("_{i}"))).unwrap();
                }
                writeln!(out, " }} {member};").unwrap();
            }
        }
    }
    out.push_str("  };\n};\n");
}
/// The tags of the published enums, by the names of their variants
/// (`foreign.names`).
fn tags(p: &Program, out: &mut String) {
    for d in &p.enums {
        let Linkage::Export(name) = &d.linkage else {
            continue;
        };
        let tags = d.variants.iter().enumerate();
        let tags: Vec<_> = tags
            .map(|(i, v)| format!("{name}_{} = {i}", v.name))
            .collect();
        writeln!(out, "enum {{ {} }};", tags.join(", ")).unwrap();
    }
}
/// A type that has a C type of its own in the header.
fn crosses(p: &Program, t: TypeId) -> bool {
    match p.types[t.0] {
        Type::U32 | Type::Bool | Type::Char | Type::Pointer(_) | Type::ForeignFn => true,
        Type::Integer { bits, .. } => bits <= 64,
        Type::Struct(s) => !p.structs[s].linkage.is_internal(),
        Type::Enum(e) => !p.enums[e].linkage.is_internal(),
        _ => false,
    }
}
/// How the definition calls a parameter.
fn local(a: &Param) -> String {
    format!("pv_l{}", a.local.0)
}
/// How the header calls each parameter of an exported function: as its
/// source does, with `_` behind a name that is taken (`foreign.names`).
fn wrapper_local(f: &Function, a: &Param) -> String {
    let name = proverb_source_print::stem(&f.locals[a.local.0].name);
    format!("pv_in{}_{name}", a.local.0)
}

fn declared_names(p: &Program, f: &Function, symbol: &str) -> Vec<String> {
    let mut taken = BTreeSet::new();
    let declared = p.header.functions.get(symbol);
    let slice = |a: &Param| matches!(p.types[f.locals[a.local.0].ty.0], Type::Slice(_));
    f.params
        .iter()
        .enumerate()
        .map(|(i, a)| {
            // C reserves names that start with `_`
            let mut name = declared
                .and_then(|d| d.params.get(i))
                .map_or("", |d| d.name.trim_start_matches('_'))
                .to_string();
            if name.is_empty() {
                name = format!("arg{i}");
            }
            let free = |name: &str, taken: &BTreeSet<String>| {
                proverb_codegen::c_identifier(name)
                    && !taken.contains(name)
                    && !(slice(a) && taken.contains(&format!("{name}_len")))
            };
            while !free(&name, &taken) {
                name.push('_');
            }
            if slice(a) {
                taken.insert(format!("{name}_len"));
            }
            taken.insert(name.clone());
            name
        })
        .collect()
}
/// A C pointer to what a borrow covers, `const` for a shared one.
fn borrow(p: &Program, exclusive: bool, ty: TypeId, of: &CType) -> String {
    let to = match of {
        CType::Text => "char".into(),
        CType::Object(name) => format!("struct {name}"),
        _ if crosses(p, ty) => declared_type(p, ty, of),
        // in the definition, an object has its own layout
        _ => c_type(p, ty),
    };
    pointer(&to, exclusive)
}
/// The C result. The definition returns a slice as a `pv_view`, which is laid
/// out as the struct that the header names (`foreign.borrow.result`).
fn result(p: &Program, f: &Function, declared: Option<&ExportSignature>) -> String {
    let (_, seen) = p.c_value(f.result);
    match (&p.types[seen.0], declared.map(|d| &d.result)) {
        (Type::Slice(_), Some(ExportResult { view: Some(v), .. })) => v.clone(),
        (Type::Slice(_), _) => "pv_view".into(),
        (Type::Pointer(to), Some(r)) if r.mode != Mode::Value => {
            borrow(p, r.mode == Mode::Mutable, *to, &r.of)
        }
        (_, Some(r)) => declared_type(p, seen, &r.of),
        _ => abi_type(p, seen),
    }
}
/// The C prototype (`foreign.value`, `foreign.borrow`), its parameters called
/// `names`. The header gives what it `declared`; the definition names types by
/// their own layouts.
fn signature(
    p: &Program,
    f: &Function,
    name: &str,
    names: &[String],
    declared: Option<&ExportSignature>,
) -> String {
    let args = f
        .params
        .iter()
        .zip(names)
        .enumerate()
        .map(|(i, (a, x))| {
            let ty = f.locals[a.local.0].ty;
            let of = declared
                .and_then(|d| d.params.get(i))
                .map_or(&CType::Plain, |d| &d.of);
            if a.mode == Mode::Value {
                return beside(&declared_type(p, p.c_value(ty).1, of), x);
            }
            let exclusive = a.mode == Mode::Mutable;
            match p.types[ty.0] {
                Type::Slice(element) => {
                    let ptr = beside(&borrow(p, exclusive, element, of), x);
                    format!("{ptr}, size_t {x}_len")
                }
                _ => beside(&borrow(p, exclusive, ty, of), x),
            }
        })
        .collect::<Vec<_>>();
    let args = match args.is_empty() {
        true => "void".into(),
        false => args.join(", "),
    };
    beside(&result(p, f, declared), &format!("{name}({args})"))
}
/// The elements of a slice that is empty where they are null: neither side of a
/// foreign call sees null (`foreign.borrow.empty`).
fn not_null(p: &Program, element: TypeId, elements: &str) -> String {
    let element = c_type(p, element);
    format!("{elements} ? ({element} *){elements} : ({element} *)_Alignof({element})")
}
/// The parameters that C sees, each with its C type and what the wrapper of an
/// imported function, whose locals hold Proverb's arguments, passes for it.
fn import_parameters(p: &Program, f: &Function) -> Vec<(String, String)> {
    let mut out = vec![];
    for a in f.c_params() {
        let (ty, x) = (f.locals[a.local.0].ty, local(a));
        match (a.mode, &p.types[ty.0]) {
            (Mode::Value, _) if p.zero_sized(ty) => (),
            // C sees one part of a value (`Program::c_value`)
            (Mode::Value, _) => {
                let (path, seen) = p.c_value(ty);
                out.push((c_type(p, seen), within(p, x, ty, &path)));
            }
            // a slice is its address and its length (`foreign.borrow`)
            (mode, Type::Slice(element)) => {
                let shared = if mode == Mode::Mutable { "" } else { "const " };
                out.push((
                    format!("{shared}{} *", c_type(p, *element)),
                    not_null(p, *element, &format!("{x}->data")),
                ));
                out.push(("size_t".into(), format!("{x}->len")));
            }
            // no local holds the address of a place without bytes
            _ if p.zero_sized(ty) => out.push(("void *".into(), "PV_NO_BYTES".into())),
            _ => out.push((format!("{} *", c_type(p, ty)), x)),
        }
    }
    out
}
/// The C prototype of an imported function, called `name`.
pub(super) fn imported(p: &Program, f: &Function, name: &str) -> String {
    let params: Vec<_> = import_parameters(p, f)
        .into_iter()
        .map(|(c, _)| c)
        .collect();
    let params = if params.is_empty() {
        "void".into()
    } else {
        params.join(", ")
    };
    format!("{} {name}({params})", c_type(p, p.c_value(f.result).1))
}
/// The arguments of the call to an imported function.
pub(super) fn passed(p: &Program, f: &Function) -> String {
    let args: Vec<_> = import_parameters(p, f)
        .into_iter()
        .map(|(_, x)| x)
        .collect();
    args.join(", ")
}
pub(super) fn enum_aliases(p: &Program, out: &mut String) {
    for (id, d) in p.enums.iter().enumerate() {
        if let (Linkage::Export(name), Some(tag)) = (&d.linkage, d.tag) {
            let of = match p.has_payload(id) {
                true => format!("struct {}", names::aggregate(p, true, id)),
                false => abi_type(p, tag),
            };
            writeln!(out, "typedef {of} {name};").unwrap();
        }
    }
}
pub(super) fn type_aliases(p: &Program, out: &mut String) {
    for (id, d) in p.structs.iter().enumerate() {
        if let Linkage::Export(name) = &d.linkage {
            writeln!(out, "typedef {} {name};", names::aggregate(p, false, id)).unwrap();
        }
    }
}
pub(super) fn published_aliases(p: &Program, out: &mut String) {
    for (name, ty) in &p.type_exports {
        let ty = ty.expect("backend validated alias target");
        let of = match p.header.aliases.get(name) {
            Some(CType::Plain) | None => c_type(p, ty),
            Some(of) => declared_type(p, ty, of),
        };
        writeln!(out, "typedef {};", beside(&of, name)).unwrap();
    }
}
/// What the generated C calls a function where foreign code gets its address.
pub(crate) fn foreign_name(p: &Program, id: usize) -> String {
    let f = &p.functions[id];
    match &f.linkage {
        Linkage::Export(name) if f.body.is_some() => name.clone(),
        _ if f.body.is_some() => format!("pv_c{id}"),
        _ => format!("pv_x{id}"),
    }
}
/// A struct as large as a borrowed slice that foreign code gets as a result.
fn view_type(p: &Program, f: &Function, declared: &mut bool, out: &mut String) {
    if matches!(p.types[f.result.0], Type::Slice(_)) && !std::mem::replace(declared, true) {
        out.push_str("typedef struct { const void *ptr; size_t len; } pv_view;\n");
    }
}
/// Declare the functions whose address foreign code gets, before the bodies
/// that give it.
pub(super) fn addresses(
    prepared: &proverb_codegen::Prepared<'_>,
    split: Option<&Split>,
    views: &mut bool,
    out: &mut String,
) {
    let p = prepared.program();
    let mut given = BTreeSet::new();
    for id in prepared.emitted_functions() {
        proverb_codegen::references(&p.functions[id], |r| {
            if let proverb_codegen::Reference::ForeignFn(id) = r {
                given.insert(id);
            }
        });
    }
    if split.is_some() {
        given.extend(prepared.emitted_functions().filter(|&id| {
            let f = &p.functions[id];
            f.body.is_some() && !f.linkage.is_internal()
        }));
    }
    for id in given {
        let f = &p.functions[id];
        let name = foreign_name(p, id);
        if f.body.is_none() {
            let symbol = prepared.foreign_symbol(id);
            writeln!(out, "extern {} PV_SYMBOL({symbol});", imported(p, f, &name)).unwrap();
            continue;
        }
        view_type(p, f, views, out);
        if let Some(layout) = split
            && !matches!(f.linkage, Linkage::Export(_))
        {
            layout.alias(&name, out);
        }
        let prefix = if matches!(f.linkage, Linkage::Export(_)) {
            ""
        } else if split.is_some() {
            "PV_PRIVATE "
        } else {
            "static inline "
        };
        let names: Vec<_> = f.params.iter().map(|a| wrapper_local(f, a)).collect();
        writeln!(out, "{prefix}{};", signature(p, f, &name, &names, None)).unwrap();
    }
}
pub(super) fn export_prototype(p: &Program, id: usize, out: &mut String) {
    let f = &p.functions[id];
    if let Linkage::Export(name) = &f.linkage
        && f.body.is_some()
    {
        let names: Vec<_> = f.params.iter().map(|a| wrapper_local(f, a)).collect();
        writeln!(out, "{};", signature(p, f, name, &names, None)).unwrap();
    }
}

pub(super) fn definition(
    prepared: &proverb_codegen::Prepared<'_>,
    id: usize,
    split: bool,
    views: &mut bool,
    declarations: &mut String,
    out: &mut String,
) {
    let p = prepared.program();
    let f = &p.functions[id];
    if f.body.is_none() || f.linkage.is_internal() {
        return;
    }
    let name = foreign_name(p, id);
    let prefix = if matches!(f.linkage, Linkage::Export(_)) {
        ""
    } else if split {
        "PV_PRIVATE "
    } else {
        "static inline "
    };
    view_type(p, f, views, declarations);
    let names: Vec<_> = f.params.iter().map(|a| wrapper_local(f, a)).collect();
    writeln!(out, "{prefix}{} {{", signature(p, f, &name, &names, None)).unwrap();
    for (a, x) in f.params.iter().zip(&names) {
        let ty = f.locals[a.local.0].ty;
        if p.zero_sized(ty) {
            // the function itself takes nothing for a type without bytes
            writeln!(out, "  (void){x};").unwrap();
        }
        if a.mode == Mode::Value
            && let (path, _) = p.c_value(ty)
            && !path.is_empty()
        {
            // C sees one part of the value (`Program::c_value`)
            let part = within(p, format!("{x}_whole"), ty, &path);
            writeln!(out, "  {} {x}_whole;\n  {part} = {x};", c_type(p, ty)).unwrap();
        }
        if a.mode != Mode::Value
            && let Type::Slice(element) = p.types[ty.0]
        {
            // C may pass null for an empty slice (`foreign.borrow.empty`),
            // and no Proverb pointer is null.
            let (slice, elements) = (c_type(p, ty), not_null(p, element, x));
            if !p.zero_sized(element) {
                writeln!(
                        out,
                        "  if ({x}_len > PTRDIFF_MAX / sizeof({})) pv_abort(\"a slice from foreign code has more bytes than any object can\");",
                        c_type(p, element)
                    )
                    .unwrap();
            }
            writeln!(out, "  {slice} {x}_slice = {{{elements}, {x}_len}};").unwrap();
        }
    }
    let args = f
        .params
        .iter()
        .zip(&names)
        .filter(|(a, _)| !p.zero_sized(f.locals[a.local.0].ty))
        .map(|(a, x)| {
            let ty = f.locals[a.local.0].ty;
            match (a.mode, &p.types[ty.0]) {
                (Mode::Value, _) if p.c_value(ty).0.is_empty() => x.clone(),
                (Mode::Value, _) => format!("{x}_whole"),
                (_, Type::Slice(_)) => format!("&{x}_slice"),
                _ => format!("({} *){x}", c_type(p, ty)),
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    if p.types[f.result.0] == Type::Unit {
        writeln!(out, "  (void){}({args});", c_function(p, id)).unwrap();
    } else if let Type::Slice(element) = p.types[f.result.0] {
        let (slice, call) = (c_type(p, f.result), c_function(p, id));
        let elements = not_null(p, element, "pv_result.data");
        writeln!(
                out,
                "  {slice} pv_result = {call}({args});\n  return (pv_view){{{elements}, pv_result.len}};"
            )
            .unwrap();
    } else if let (path, _) = p.c_value(f.result)
        && !path.is_empty()
    {
        let (whole, call) = (c_type(p, f.result), c_function(p, id));
        let part = within(p, "pv_result".into(), f.result, &path);
        writeln!(
            out,
            "  {whole} pv_result = {call}({args});\n  return {part};"
        )
        .unwrap();
    } else {
        writeln!(out, "  return {}({args});", c_function(p, id)).unwrap();
    }
    out.push_str("}\n");
}
fn mark(p: &Program, t: TypeId, used: &mut [bool]) {
    if used[t.0] {
        return;
    }
    used[t.0] = true;
    match p.types[t.0] {
        Type::Struct(s) => {
            for f in &p.structs[s].fields {
                mark(p, f.ty, used);
            }
        }
        Type::Enum(e) => {
            for t in p.enums[e].variants.iter().flat_map(|v| &v.fields) {
                mark(p, *t, used);
            }
        }
        Type::Pointer(to) if crosses(p, to) => mark(p, to, used),
        _ => {}
    }
}
/// What a borrow covers, as far as C sees it: an object has no layout there.
fn mark_borrowed(p: &Program, t: TypeId, used: &mut [bool]) {
    if crosses(p, t) {
        mark(p, t, used);
    }
}
/// The payloads in the struct that C gets for an `Option` or a `Result`, each
/// as C sees it (`foreign.result`).
fn payloads(p: &Program, t: TypeId) -> Vec<TypeId> {
    let Type::Struct(s) = p.types[t.0] else {
        return vec![];
    };
    let [_, payload] = &p.structs[s].fields[..] else {
        return vec![];
    };
    let Type::Enum(e) = p.types[payload.ty.0] else {
        return vec![];
    };
    let variants = p.enums[e].variants.iter();
    variants
        .flat_map(|v| &v.fields)
        .map(|held| p.c_value(*held).1)
        .collect()
}
/// The types that the header needs for a result.
fn mark_result(p: &Program, t: TypeId, of: &CType, used: &mut [bool]) {
    match (&p.types[t.0], of) {
        (_, CType::Result(of)) => {
            for (held, (_, of)) in payloads(p, t).into_iter().zip(&of.members) {
                mark_result(p, held, of, used);
            }
        }
        (Type::Unit, _) => (),
        (Type::Slice(element), _) => mark(p, *element, used),
        (Type::Pointer(to), _) => mark_borrowed(p, *to, used),
        _ => mark(p, t, used),
    }
}
/// Declare a type of the header that is laid out by what its name says. The
/// header of another package may define it too, unless the name contains a type
/// that is not `built_in` (`foreign.names`).
fn view(name: &str, fields: &str, built_in: bool, out: &mut String) {
    let view = format!("typedef struct {name} {{ {fields} }} {name};");
    if built_in {
        let guard = format!("PROVERB_{name}");
        writeln!(out, "#ifndef {guard}\n#define {guard}\n{view}\n#endif").unwrap();
    } else {
        writeln!(out, "{view}").unwrap();
    }
}
/// Declare the struct that C gets for an `Option` or a `Result`, after those
/// that it contains. It is known by its name: one name is one type
/// (`foreign.names`).
fn result_struct<'p>(
    p: &Program,
    t: TypeId,
    of: &'p CType,
    known: &mut BTreeSet<&'p str>,
    out: &mut String,
) {
    let CType::Result(of) = of else {
        return;
    };
    let held = payloads(p, t);
    for (t, (_, of)) in held.iter().zip(&of.members) {
        result_struct(p, *t, of, known, out);
    }
    if !known.insert(&of.name) {
        return;
    }
    let mut fields = "uint8_t tag;".to_string();
    if !held.is_empty() {
        fields.push_str(" union {");
        for (t, (name, of)) in held.iter().zip(&of.members) {
            write!(fields, " {};", beside(&declared_type(p, *t, of), name)).unwrap();
        }
        fields.push_str(" };");
    }
    view(&of.name, &fields, built_in_result(p, t, of), out);
}
fn built_in_result(p: &Program, t: TypeId, of: &CResult) -> bool {
    payloads(p, t)
        .into_iter()
        .zip(&of.members)
        .all(|(t, (_, of))| match of {
            CType::Result(of) => built_in_result(p, t, of),
            CType::Tag(_) => false,
            // its parameters may have any type
            CType::Function(_) => false,
            _ => of.objects().is_empty() && built_in(p, t),
        })
}
/// Whether a type's C name contains built-in types only (`foreign.names`).
fn built_in(p: &Program, t: TypeId) -> bool {
    match p.types[t.0] {
        Type::Struct(_) | Type::Enum(_) => false,
        Type::Pointer(to) => !crosses(p, to) || built_in(p, to),
        _ => true,
    }
}
/// The objects that exported functions borrow or give away, which C declares and
/// never defines, and the structs that hold a borrowed slice, an `Option` or a
/// `Result` as a result.
fn borrowed_types(p: &Program, out: &mut String) {
    let mut objects = BTreeSet::new();
    let mut views = BTreeSet::new();
    let mut results = BTreeSet::new();
    for f in &p.functions {
        let Linkage::Export(name) = &f.linkage else {
            continue;
        };
        let Some(s) = p.header.functions.get(name) else {
            continue;
        };
        for of in s.params.iter().map(|a| &a.of).chain([&s.result.of]) {
            for name in of.objects() {
                if objects.insert(name) {
                    writeln!(out, "struct {name};").unwrap();
                }
            }
        }
        result_struct(p, f.result, &s.result.of, &mut results, out);
        if let (Type::Slice(element), Some(view)) = (&p.types[f.result.0], &s.result.view)
            && views.insert(view)
        {
            let ptr = borrow(p, s.result.mode == Mode::Mutable, *element, &s.result.of);
            let fields = format!("{}; size_t len;", beside(&ptr, "ptr"));
            self::view(view, &fields, built_in(p, *element), out);
        }
    }
}
pub(super) fn tag(p: &Program) -> Option<u64> {
    let mut hash = 0xcbf29ce484222325u64;
    let mut any = false;
    for l in p
        .structs
        .iter()
        .map(|d| &d.linkage)
        .chain(p.functions.iter().map(|f| &f.linkage))
    {
        if let Linkage::Export(n) = l {
            any = true;
            for b in n.bytes().chain([0]) {
                hash = (hash ^ u64::from(b)).wrapping_mul(0x100000001b3);
            }
        }
    }
    let enums = p.enums.iter().filter_map(|d| match &d.linkage {
        Linkage::Export(name) => Some(name),
        _ => None,
    });
    for name in p.type_exports.iter().map(|(name, _)| name).chain(enums) {
        any = true;
        for b in name.bytes().chain([0]) {
            hash = (hash ^ u64::from(b)).wrapping_mul(0x100000001b3);
        }
    }
    any.then_some(hash)
}
/// Keep private type names from unrelated generated headers from colliding.
/// Public names are explicitly selected and are never rewritten.
pub fn namespace_types(p: &Program, text: &str) -> String {
    namespace_with(tag(p), text)
}

pub(super) fn namespace_with(tag: Option<u64>, text: &str) -> String {
    let Some(tag) = tag else {
        return text.into();
    };
    let mut out = String::with_capacity(text.len());
    let mut start = 0;
    while start < text.len() {
        let b = text.as_bytes()[start];
        if b == b'/' && text[start..].starts_with("/*") {
            let end = text[start + 2..]
                .find("*/")
                .map_or(text.len(), |i| start + 4 + i);
            out.push_str(&text[start..end]);
            start = end;
        } else if b == b'/' && text[start..].starts_with("//") {
            let end = text[start..].find('\n').map_or(text.len(), |i| start + i);
            out.push_str(&text[start..end]);
            start = end;
        } else if matches!(b, b'"' | b'\'') {
            let mut end = start + 1;
            while end < text.len() {
                let next = text.as_bytes()[end];
                end += 1;
                if next == b {
                    break;
                }
                if next == b'\\' && end < text.len() {
                    end += 1;
                }
            }
            out.push_str(&text[start..end]);
            start = end;
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let mut end = start + 1;
            while end < text.len()
                && (text.as_bytes()[end].is_ascii_alphanumeric() || text.as_bytes()[end] == b'_')
            {
                end += 1;
            }
            let word = &text[start..end];
            if ["pv_s", "pv_e", "pv_t", "pv_a"].iter().any(|pre| {
                word.strip_prefix(pre)
                    .is_some_and(|tail| tail.starts_with(|c: char| c.is_ascii_digit()))
            }) {
                write!(out, "pv_{tag:x}_{}", &word[3..]).unwrap();
            } else {
                out.push_str(word);
            }
            start = end;
        } else {
            let ch = text[start..].chars().next().unwrap();
            out.push(ch);
            start += ch.len_utf8();
        }
    }
    out
}
/// What every caller promises (`foreign.caller`, 5 and 6), said once.
const CALLERS: &str = "\
/* Nothing checks a call from C. The comment above a function says what its
 * caller promises. Every caller also promises that:
 * - this holds against every thread, and what another thread did to the
 *   arguments before the call is complete and visible;
 * - a call stays on one thread until it returns, is not made from a signal
 *   handler, and its thread is not cancelled before that;
 * - the library stays loaded while one of its functions or threads runs, and
 *   until each thread that called it has ended;
 * - after `fork`, the child calls no function of this library before it runs
 *   another program.
 */
";
/// What a caller of one function promises, above its prototype
/// (`foreign.report`).
fn promises(declared: Option<&ExportSignature>, names: &[String], out: &mut String) {
    let Some(d) = declared.filter(|d| !d.promises.is_empty()) else {
        return;
    };
    out.push_str("/* The caller promises:\n");
    for p in &d.promises {
        // a type of the source may hold a comment
        let says = p.says.replace("*/", "* /");
        match p.of {
            Some(at) => writeln!(out, " * - `{}` {says}.", names[at]).unwrap(),
            None => writeln!(out, " * - {says}").unwrap(),
        }
    }
    out.push_str(" */\n");
}
/// A standalone C header: named functions, published type aliases, and their
/// complete layout dependencies. No bodies or private function declarations.
pub fn header(p: &Program) -> Result<String> {
    header_prepared(proverb_codegen::Interface::new(p, 0)?)
}
pub fn header_prepared(interface: proverb_codegen::Interface<'_>) -> Result<String> {
    let p = interface.program();
    let mut used = vec![false; p.types.len()];
    for (i, t) in p.types.iter().enumerate() {
        let linkage = match t {
            Type::Struct(s) => &p.structs[*s].linkage,
            Type::Enum(e) => &p.enums[*e].linkage,
            _ => continue,
        };
        if matches!(linkage, Linkage::Export(_)) {
            mark(p, TypeId(i), &mut used);
        }
    }
    for f in &p.functions {
        if matches!(f.linkage, Linkage::Export(_)) {
            for a in &f.params {
                let ty = f.locals[a.local.0].ty;
                match p.types[ty.0] {
                    Type::Slice(element) => mark(p, element, &mut used),
                    _ if a.mode != Mode::Value => mark_borrowed(p, ty, &mut used),
                    _ => mark(p, p.c_value(ty).1, &mut used),
                }
            }
            let of = match &f.linkage {
                Linkage::Export(name) => p.header.functions.get(name),
                _ => None,
            }
            .map_or(&CType::Plain, |s| &s.result.of);
            mark_result(p, p.c_value(f.result).1, of, &mut used);
        }
    }
    for (_, ty) in &p.type_exports {
        mark(p, ty.expect("backend validated alias target"), &mut used);
    }
    let guard = format!("PROVERB_{:X}_H", tag(p).unwrap_or(0));
    let mut out = format!(
        "#ifndef {guard}\n#define {guard}\n#include <assert.h>\n#include <stddef.h>\n#include <stdint.h>\n#include <stdbool.h>\n"
    );
    crate::target_assertions(p, "static_assert", &mut out);
    for (i, t) in p.types.iter().enumerate() {
        if used[i]
            && let Type::Struct(s) = t
        {
            let name = names::aggregate(p, false, *s);
            writeln!(out, "typedef struct {name} {name};").unwrap();
        }
    }
    // the type of a function pointer in a field may name any of them
    enum_aliases(p, &mut out);
    type_aliases(p, &mut out);
    tags(p, &mut out);
    for (i, selected) in used.iter().enumerate() {
        if *selected && direct_type(p, TypeId(i)).is_none() {
            let of = match p.types[i] {
                Type::Pointer(to) if !crosses(p, to) => "void *".into(),
                Type::Enum(e) => match (p.enums[e].tag, p.has_payload(e)) {
                    (Some(tag), false) => abi_type(p, tag),
                    _ => format!("struct {}", names::aggregate(p, true, e)),
                },
                // where a declaration has no place for the signature
                Type::ForeignFn => "void (*)(void)".into(),
                _ => representation(p, TypeId(i)),
            };
            writeln!(out, "typedef {};", beside(&of, &c_type(p, TypeId(i)))).unwrap();
        }
    }
    let layouts = proverb_codegen::native_layout::layouts(p)?;
    let mut state = vec![0; p.types.len()];
    for (i, selected) in used.iter().enumerate() {
        if *selected {
            declaration(
                p,
                TypeId(i),
                Some(&p.header),
                &layouts,
                &mut state,
                &mut out,
            )?;
        }
    }
    published_aliases(p, &mut out);
    borrowed_types(p, &mut out);
    if p.functions
        .iter()
        .any(|f| matches!(f.linkage, Linkage::Export(_)))
    {
        out.push_str(CALLERS);
    }
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n");
    for f in &p.functions {
        if let Linkage::Export(name) = &f.linkage {
            let names = declared_names(p, f, name);
            let declared = p.header.functions.get(name);
            promises(declared, &names, &mut out);
            writeln!(out, "{};", signature(p, f, name, &names, declared)).unwrap();
        }
    }
    out.push_str("#ifdef __cplusplus\n}\n#endif\n#endif\n");
    Ok(namespace_types(p, &out))
}
