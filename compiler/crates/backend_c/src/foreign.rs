//! Foreign wrappers contain only ABI adaptation, never synthesized validation.
use super::*;

fn identifier(s: &str) -> bool {
    !s.is_empty()
        && !s.starts_with("pv_")
        && !s.starts_with('_')
        && s.bytes()
            .enumerate()
            .all(|(i, b)| b.is_ascii_alphabetic() || b == b'_' || (i > 0 && b.is_ascii_digit()))
        && ![
            "auto",
            "break",
            "case",
            "char",
            "const",
            "continue",
            "default",
            "do",
            "double",
            "else",
            "enum",
            "extern",
            "float",
            "for",
            "goto",
            "if",
            "inline",
            "int",
            "long",
            "register",
            "restrict",
            "return",
            "short",
            "signed",
            "sizeof",
            "static",
            "struct",
            "switch",
            "typedef",
            "union",
            "unsigned",
            "void",
            "volatile",
            "while",
            "bool",
            "true",
            "false",
            "main",
            "malloc",
            "free",
            "abort",
            "fputs",
            "fputc",
            "stderr",
            "uint32_t",
            "uint64_t",
            "UINT32_MAX",
            "UINT32_C",
        ]
        .contains(&s)
}
/// Qualification uses retained source properties as well as runtime fields.
/// A removed logical field cannot turn an ineligible type into a C value.
fn admitted(p: &Program, ty: TypeId, seen: &mut [Option<bool>]) -> bool {
    if let Some(result) = seen[ty.0] {
        return result;
    }
    // A recursive by-value occurrence has no finite layout.
    seen[ty.0] = Some(false);
    let result = match p.types[ty.0] {
        Type::U32 | Type::Bool => true,
        Type::Struct(s) => {
            let d = &p.structs[s];
            !d.linkage.is_internal()
                && d.copy
                && d.discard
                && !d.has_erased_fields
                && !d.fields.is_empty()
                && d.fields.iter().all(|f| admitted(p, f.ty, seen))
        }
        _ => false,
    };
    seen[ty.0] = Some(result);
    result
}
pub(super) fn validate_interface(p: &Program) -> Result<()> {
    let mut values = vec![None; p.types.len()];
    for (i, t) in p.types.iter().enumerate() {
        if let Type::Struct(s) = t
            && !p.structs[*s].linkage.is_internal()
            && !admitted(p, TypeId(i), &mut values)
        {
            return Err(format!(
                "{}: extern type is not a conservative C value type",
                p.structs[*s].name
            ));
        }
    }
    for d in &p.enums {
        if !d.linkage.is_internal() {
            return Err(format!(
                "{}: extern enum representation is not supported",
                d.name
            ));
        }
    }
    for (name, ty) in &p.type_exports {
        if !ty.is_some_and(|t| admitted(p, t, &mut values)) {
            return Err(format!(
                "{name}: published alias target is not a conservative C value type"
            ));
        }
    }
    let mut names = BTreeSet::new();
    for name in p
        .structs
        .iter()
        .map(|d| &d.linkage)
        .chain(p.functions.iter().map(|f| &f.linkage))
        .filter_map(|l| match l {
            Linkage::Export(n) => Some(n),
            _ => None,
        })
        .chain(p.type_exports.iter().map(|(name, _)| name))
    {
        if !identifier(name) {
            return Err(format!(
                "{name}: foreign name is not an available C identifier"
            ));
        }
        if !names.insert(name) {
            return Err(format!("{name}: foreign export name is duplicated"));
        }
    }
    for d in &p.structs {
        if !d.linkage.is_internal() {
            let mut fields = BTreeSet::new();
            for f in &d.fields {
                if !identifier(&f.name) || !fields.insert(&f.name) {
                    return Err(format!(
                        "{}: field {} is not a unique available C identifier",
                        d.name, f.name
                    ));
                }
            }
        }
    }
    Ok(())
}

fn abi_type(p: &Program, t: TypeId) -> String {
    match p.types[t.0] {
        Type::U32 => "uint32_t".into(),
        Type::Bool => "bool".into(),
        Type::Unit => "void".into(),
        Type::Struct(s) => {
            if let Linkage::Export(n) = &p.structs[s].linkage {
                n.clone()
            } else {
                c_type(t)
            }
        }
        _ => unreachable!("core checked the foreign signature"),
    }
}
fn signature(p: &Program, f: &Function, name: &str) -> String {
    let args = f
        .params
        .iter()
        .map(|a| format!("{} pv_l{}", abi_type(p, f.locals[a.local.0].ty), a.local.0))
        .collect::<Vec<_>>();
    format!(
        "{} {name}({})",
        abi_type(p, f.result),
        if args.is_empty() {
            "void".into()
        } else {
            args.join(", ")
        }
    )
}
pub(super) fn type_aliases(p: &Program, out: &mut String) {
    for (id, d) in p.structs.iter().enumerate() {
        if let Linkage::Export(name) = &d.linkage {
            writeln!(out, "typedef pv_s{id} {name};").unwrap();
        }
    }
}
pub(super) fn published_aliases(p: &Program, out: &mut String) {
    for (name, ty) in &p.type_exports {
        writeln!(
            out,
            "typedef {} {name};",
            c_type(ty.expect("backend validated alias target"))
        )
        .unwrap();
    }
}
pub(super) fn definitions(p: &Program, out: &mut String) {
    for (id, f) in p.functions.iter().enumerate() {
        if f.body.is_none() || f.linkage.is_internal() {
            continue;
        }
        let (prefix, name) = match &f.linkage {
            Linkage::Export(n) => ("", n.clone()),
            _ => ("static inline ", format!("pv_c{id}")),
        };
        writeln!(out, "{prefix}{} {{", signature(p, f, &name)).unwrap();
        let args = f
            .params
            .iter()
            .map(|a| format!("pv_l{}", a.local.0))
            .collect::<Vec<_>>()
            .join(", ");
        if p.types[f.result.0] == Type::Unit {
            writeln!(out, "  (void){}({args});", c_function(id)).unwrap();
        } else {
            writeln!(out, "  return {}({args});", c_function(id)).unwrap();
        }
        out.push_str("}\n");
    }
}
fn mark(p: &Program, t: TypeId, used: &mut [bool]) {
    if used[t.0] {
        return;
    }
    used[t.0] = true;
    if let Type::Struct(s) = p.types[t.0] {
        for f in &p.structs[s].fields {
            mark(p, f.ty, used);
        }
    }
}
fn tag(p: &Program) -> Option<u64> {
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
    for (name, _) in &p.type_exports {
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
    let Some(tag) = tag(p) else {
        return text.into();
    };
    let mut out = String::with_capacity(text.len());
    let mut start = 0;
    while start < text.len() {
        let b = text.as_bytes()[start];
        if b.is_ascii_alphabetic() || b == b'_' {
            let mut end = start + 1;
            while end < text.len()
                && (text.as_bytes()[end].is_ascii_alphanumeric() || text.as_bytes()[end] == b'_')
            {
                end += 1;
            }
            let word = &text[start..end];
            if ["pv_s", "pv_e", "pv_t"].iter().any(|pre| {
                word.strip_prefix(pre).is_some_and(|tail| {
                    !tail.is_empty() && tail.bytes().all(|b| b.is_ascii_digit())
                })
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
/// A standalone C header: named functions, published type aliases, and their
/// complete layout dependencies. No bodies or private function declarations.
pub fn header(p: &Program) -> Result<String> {
    validate_interface(p)?;
    let mut used = vec![false; p.types.len()];
    for (s, d) in p.structs.iter().enumerate() {
        if matches!(d.linkage, Linkage::Export(_)) {
            for (i, t) in p.types.iter().enumerate() {
                if *t == Type::Struct(s) {
                    mark(p, TypeId(i), &mut used);
                }
            }
        }
    }
    for f in &p.functions {
        if matches!(f.linkage, Linkage::Export(_)) {
            for a in &f.params {
                mark(p, f.locals[a.local.0].ty, &mut used);
            }
            if p.types[f.result.0] != Type::Unit {
                mark(p, f.result, &mut used);
            }
        }
    }
    for (_, ty) in &p.type_exports {
        mark(p, ty.expect("backend validated alias target"), &mut used);
    }
    let guard = format!("PROVERB_{:X}_H", tag(p).unwrap_or(0));
    let mut out =
        format!("#ifndef {guard}\n#define {guard}\n#include <stdint.h>\n#include <stdbool.h>\n");
    for (i, t) in p.types.iter().enumerate() {
        if used[i]
            && let Type::Struct(s) = t
        {
            writeln!(out, "typedef struct pv_s{s} pv_s{s};").unwrap();
        }
    }
    for (i, selected) in used.iter().enumerate() {
        if *selected {
            writeln!(
                out,
                "typedef {} {};",
                representation(p, TypeId(i)),
                c_type(TypeId(i))
            )
            .unwrap();
        }
    }
    let mut state = vec![0; p.types.len()];
    for (i, selected) in used.iter().enumerate() {
        if *selected {
            declaration(p, TypeId(i), &mut state, &mut out)?;
        }
    }
    type_aliases(p, &mut out);
    published_aliases(p, &mut out);
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n");
    for f in &p.functions {
        if let Linkage::Export(name) = &f.linkage {
            writeln!(out, "{};", signature(p, f, name)).unwrap();
        }
    }
    out.push_str("#ifdef __cplusplus\n}\n#endif\n#endif\n");
    Ok(namespace_types(p, &out))
}
