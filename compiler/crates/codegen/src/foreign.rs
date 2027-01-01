use super::*;
pub fn identifier(s: &str) -> bool {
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
            "memcpy",
            "__divti3",
            "__udivti3",
            "__modti3",
            "__umodti3",
            "__divmodti4",
            "__udivmodti4",
            "__multi3",
            "__muloti4",
            "memmove",
            "memset",
            "abort",
            "fputs",
            "fputc",
            "stderr",
            "uint32_t",
            "uint64_t",
            "UINT32_MAX",
            "PTRDIFF_MAX",
            "UINT32_C",
        ]
        .contains(&s)
}
/// What C calls the payload of a variant in the union of an `extern enum`: the
/// variant's name in snake case, as `Result` has `ok` and `err`.
pub fn member(variant: &str) -> String {
    let mut out = String::new();
    let mut before = None;
    let mut letters = variant.chars().peekable();
    while let Some(c) = letters.next() {
        let starts = c.is_ascii_uppercase()
            && before.is_some_and(|b: char| {
                b != '_'
                    && (!b.is_ascii_uppercase()
                        || letters.peek().is_some_and(char::is_ascii_lowercase))
            });
        if starts {
            out.push('_');
        }
        out.push(c.to_ascii_lowercase());
        before = Some(c);
    }
    out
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
        Type::U32 | Type::Bool | Type::Char | Type::Pointer(_) | Type::ForeignFn => true,
        Type::Integer { bits, .. } => bits <= 64,
        Type::Struct(s) => {
            let d = &p.structs[s];
            !d.linkage.is_internal()
                && d.copy
                && d.discard
                && !d.has_erased_fields
                && !d.fields.is_empty()
                && d.fields.iter().all(|f| admitted(p, f.ty, seen))
        }
        Type::Enum(e) => {
            let d = &p.enums[e];
            !d.linkage.is_internal()
                && d.tag.is_some()
                && d.variants
                    .iter()
                    .all(|v| v.fields.iter().all(|t| admitted(p, *t, seen)))
        }
        _ => false,
    };
    seen[ty.0] = Some(result);
    result
}
/// A parameter's form (`foreign.borrow`): a plain value, or a borrow of one,
/// of a slice of them or of an object. A text is a slice of bytes here. Of a
/// function that the header does not name (`foreign.callback.type`), foreign code
/// has only the address of whatever is borrowed.
fn crosses(p: &Program, named: bool, mode: Mode, ty: TypeId, seen: &mut [Option<bool>]) -> bool {
    match (mode, &p.types[ty.0]) {
        (Mode::Value, _) => admitted(p, ty, seen) || owner(p, ty),
        (_, Type::Slice(element)) => admitted(p, *element, seen),
        // C holds the address of an object and never looks inside
        (_, Type::Struct(_) | Type::Enum(_)) => true,
        _ => !named || admitted(p, ty, seen),
    }
}
/// A result's form. A borrowed one is a pointer here, or the slice itself
/// (`foreign.borrow.result`).
fn returns(p: &Program, ty: TypeId, seen: &mut [Option<bool>]) -> bool {
    match p.types[ty.0] {
        Type::Unit => true,
        Type::Slice(element) => admitted(p, element, seen),
        _ => admitted(p, ty, seen) || owner(p, ty) || tagged(p, ty, seen),
    }
}
/// The struct that foreign code gets for an `Option` or a `Result`
/// (`foreign.result`), as erasure made it: a tag, then a union of plain values,
/// single pointers and structs of this form.
fn tagged(p: &Program, ty: TypeId, seen: &mut [Option<bool>]) -> bool {
    let Type::Struct(s) = p.types[ty.0] else {
        return false;
    };
    let d = &p.structs[s];
    let byte = Type::Integer {
        bits: 8,
        signed: false,
    };
    let payloads = match &d.fields[..] {
        [tag] | [tag, _] if p.types[tag.ty.0] != byte => return false,
        [_] => return !d.linkage.is_internal(),
        [_, payload] => match p.types[payload.ty.0] {
            Type::Enum(e) if p.enums[e].untagged => &p.enums[e].variants,
            _ => return false,
        },
        _ => return false,
    };
    !d.linkage.is_internal()
        && payloads.iter().all(|v| {
            matches!(v.fields[..], [held]
                if admitted(p, held, seen) || owner(p, held) || tagged(p, held, seen))
        })
}
/// A type of Proverb of which one pointer is all that runs, and which crosses
/// as that pointer (`foreign.own.cross`): a struct, or an enum stored as a
/// pointer that may be null. Core checked which may.
fn owner(p: &Program, ty: TypeId) -> bool {
    let (path, seen) = p.c_value(ty);
    !path.is_empty()
        && matches!(p.types[ty.0], Type::Struct(_) | Type::Enum(_))
        && matches!(p.types[seen.0], Type::Pointer(_) | Type::ForeignFn)
}
pub(crate) fn validate_interface(p: &Program) -> Result<()> {
    let mut values = vec![None; p.types.len()];
    for (i, t) in p.types.iter().enumerate() {
        if let Type::Struct(s) = t
            && !p.structs[*s].linkage.is_internal()
            && !admitted(p, TypeId(i), &mut values)
            && !tagged(p, TypeId(i), &mut values)
        {
            return Err(format!(
                "{}: extern type is not a conservative C value type",
                p.structs[*s].name
            ));
        }
    }
    for (i, t) in p.types.iter().enumerate() {
        // An enum with a tag of its own need not reach C. One that a
        // signature names is checked there.
        if let Type::Enum(e) = t
            && matches!(p.enums[*e].linkage, Linkage::Export(_))
            && !admitted(p, TypeId(i), &mut values)
        {
            return Err(format!(
                "{}: extern type is not a conservative C value type",
                p.enums[*e].name
            ));
        }
    }
    for f in &p.functions {
        // A function without a body is an import, run by its binding
        // (`validate_binding`), and publishes nothing.
        if f.body.is_some()
            && !f.linkage.is_internal()
            && (f.params.iter().any(|a| {
                let named = matches!(f.linkage, Linkage::Export(_));
                !crosses(p, named, a.mode, f.locals[a.local.0].ty, &mut values)
            }) || !returns(p, f.result, &mut values))
        {
            return Err(format!(
                "{}: extern signature is not a conservative C interface",
                f.name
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
        .chain(p.enums.iter().map(|d| &d.linkage))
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
    for d in &p.enums {
        let Linkage::Export(name) = &d.linkage else {
            continue;
        };
        for v in &d.variants {
            let constant = format!("{name}_{}", v.name);
            if !identifier(&constant) || names.contains(&constant) {
                return Err(format!(
                    "{constant}: foreign name is not an available C identifier"
                ));
            }
        }
        let payloads = d.variants.iter().filter(|v| !v.fields.is_empty());
        let mut members = BTreeSet::new();
        for member in payloads.map(|v| member(&v.name)) {
            if member == "tag" || !identifier(&member) || !members.insert(member.clone()) {
                return Err(format!(
                    "{name}: payload {member} is not a unique available C identifier"
                ));
            }
        }
    }
    for signature in p.header.functions.values() {
        let params = signature.params.iter().map(|a| &a.of);
        for of in params.chain([&signature.result.of]) {
            if let Some(name) = of.objects().iter().find(|name| !identifier(name)) {
                return Err(format!(
                    "{name}: foreign name is not an available C identifier"
                ));
            }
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

/// `name` declared with the C type `ty`, or a star or the parameters of a
/// function in its place. In the type of a pointer to a function, the name stands
/// behind the star: `bool (*name)(uint32_t)`.
pub fn beside(ty: &str, name: &str) -> String {
    if let Some(at) = ty.find("(*").and_then(|_| ty.find(')')) {
        return format!("{}{name}{}", &ty[..at], &ty[at..]);
    }
    let space = if ty.ends_with('*') { "" } else { " " };
    format!("{ty}{space}{name}")
}
/// The C type of a pointer to `ty`, which may not be written through one that is
/// not `exclusive`.
pub fn pointer(ty: &str, exclusive: bool) -> String {
    match exclusive {
        true => beside(ty, "*"),
        // `const` after a pointer type is the pointer's own
        false if ty.ends_with('*') || ty.contains("(*") => beside(ty, "const *"),
        false => format!("const {ty} *"),
    }
}
#[cfg(test)]
mod spelling {
    use super::{beside, pointer};
    #[test]
    fn a_name_stands_inside_the_type_of_a_function_pointer() {
        let less = "bool (*)(uint32_t, const void *)";
        assert_eq!(beside("void *", "x"), "void *x");
        assert_eq!(beside(less, "x"), "bool (*x)(uint32_t, const void *)");
        // a function that returns one, a pointer to that function, and its name
        let get = beside(&beside(less, "(*)(size_t)"), "get");
        assert_eq!(get, "bool (*(*get)(size_t))(uint32_t, const void *)");
        assert_eq!(
            pointer(less, false),
            "bool (*const *)(uint32_t, const void *)"
        );
        assert_eq!(
            beside(&pointer(less, true), "x"),
            "bool (**x)(uint32_t, const void *)"
        );
        assert_eq!(pointer("uint8_t", false), "const uint8_t *");
        assert_eq!(pointer("void *", false), "void *const *");
    }
}
