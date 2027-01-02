//! Foreign wrappers contain only ABI adaptation, never synthesized validation.
use super::*;

fn abi_type(p: &Program, t: TypeId) -> String {
    match p.types[t.0] {
        Type::U32 => "uint32_t".into(),
        Type::Bool => "bool".into(),
        Type::Integer { .. } => representation(p, t),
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
        .map(|a| {
            let (ty, l) = (f.locals[a.local.0].ty, a.local.0);
            match p.types[ty.0] {
                // Spike: a slice crosses as a pointer and a length.
                Type::Slice(e) => format!(
                    "{}{} *pv_l{l}_data, size_t pv_l{l}_len",
                    if a.mode == Mode::Shared { "const " } else { "" },
                    abi_type(p, e)
                ),
                _ => format!("{} pv_l{l}", abi_type(p, ty)),
            }
        })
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
pub(super) fn definitions(prepared: &proverb_codegen::Prepared<'_>, out: &mut String) {
    let p = prepared.program();
    for (id, f) in p.functions.iter().enumerate() {
        if !prepared.emits(id) || f.body.is_none() || f.linkage.is_internal() {
            continue;
        }
        let (prefix, name) = match &f.linkage {
            Linkage::Export(n) => ("PV_EXPORT ", n.clone()),
            _ => ("static inline ", format!("pv_c{id}")),
        };
        writeln!(out, "{prefix}{} {{", signature(p, f, &name)).unwrap();
        for a in &f.params {
            let (ty, l) = (f.locals[a.local.0].ty, a.local.0);
            if let Type::Slice(e) = p.types[ty.0] {
                // `issues/target-width-slice-lengths.md`: a slice stores a
                // 32-bit length, so a longer buffer cannot be handed over.
                writeln!(
                    out,
                    "  if (pv_l{l}_len > UINT32_MAX) pv_abort(\"slice longer than 4 GiB\");\n  {} pv_l{l} = {{({} *)pv_l{l}_data, (uint32_t)pv_l{l}_len}};",
                    c_type(ty),
                    c_type(e)
                )
                .unwrap();
            }
        }
        let args = f
            .params
            .iter()
            .map(|a| {
                let slice = matches!(p.types[f.locals[a.local.0].ty.0], Type::Slice(_));
                format!("{}pv_l{}", if slice { "&" } else { "" }, a.local.0)
            })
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
    header_prepared(proverb_codegen::Interface::new(p, 0)?)
}
pub fn header_prepared(interface: proverb_codegen::Interface<'_>) -> Result<String> {
    let p = interface.program();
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
            for a in f.params.iter().filter(|a| a.mode == Mode::Value) {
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
        format!("#ifndef {guard}\n#define {guard}\n#include <stddef.h>\n#include <stdint.h>\n#include <stdbool.h>\n");
    crate::target_assertions(p, &mut out);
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
