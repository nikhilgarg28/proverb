use super::*;
use proverb_source_print::{Scope, leaf, stem};

pub(super) fn aggregate(p: &Program, en: bool, id: usize) -> String {
    let (prefix, name) = if en {
        ('e', p.enums[id].name.as_str())
    } else {
        ('s', p.structs[id].name.as_str())
    };
    format!("pv_{prefix}{id}_{}", stem(leaf(name)))
}

pub(super) fn variant(p: &Program, id: usize, v: usize) -> String {
    let name = &p.enums[id].variants[v].name;
    format!("pv_v{v}_{}", stem(name))
}

pub(super) fn tag(p: &Program, id: usize, v: usize) -> String {
    format!(
        "{}_{}",
        aggregate(p, true, id),
        variant(p, id, v).strip_prefix("pv_").unwrap()
    )
}

/// The `pv_` namespace is unavailable to foreign declarations. The kind and
/// index keep arbitrary source spellings from colliding with runtime helpers
/// or with each other, including overloaded and specialized declarations.
pub fn function(p: &Program, id: usize) -> String {
    let path = &p.functions[id].name;
    let short = leaf(path);
    let owner = path[..path.len() - short.len()].trim_end_matches("::");
    let owner = leaf(owner);
    if owner.is_empty() {
        format!("pv_fn{id}_{}", stem(short))
    } else {
        format!("pv_fn{id}_{}_{}", stem(owner), stem(short))
    }
}

pub(super) fn data(p: &Program, id: usize) -> String {
    format!("pv_data{id}_{}", stem(leaf(&p.statics[id].name)))
}

fn available(name: &str) -> bool {
    // The runtime headers include uppercase macros and mixed-case Windows
    // aliases such as GetMessage. Preserve those spellings inside the
    // backend's prefix. Reserve the lowercase macros separately.
    !name.bytes().any(|b| b.is_ascii_uppercase())
        && proverb_codegen::c_identifier(name)
        && !name.ends_with("_t")
        && !["atomic_", "pthread_", "thrd_", "mtx_", "cnd_", "tss_"]
            .iter()
            .any(|prefix| name.starts_with(prefix))
        && ![
            "aligned_alloc",
            "assert",
            "errno",
            "offsetof",
            "interface",
            "small",
            "near",
            "far",
            "pascal",
            "cdecl",
            "thread_local",
            "static_assert",
            "alignas",
            "alignof",
            "noreturn",
            "stdin",
            "stdout",
            "linux",
            "unix",
        ]
        .contains(&name)
}

pub(super) fn locals(p: &Program, f: &Function) -> Vec<String> {
    let mut scope = Scope::default();
    let mut visible = BTreeSet::new();
    references(f, |reference| {
        if let Reference::ForeignFn(id) = reference
            && let Linkage::Export(name) = &p.functions[id].linkage
        {
            visible.insert(name.as_str());
        }
    });
    f.locals
        .iter()
        .enumerate()
        .map(|(id, local)| {
            let base = stem(local.name.split('\'').next().unwrap());
            let fallback = || format!("pv_local{id}_{base}");
            let preferred = if available(&base) && !visible.contains(base.as_str()) {
                base.clone()
            } else {
                fallback()
            };
            scope.choose(preferred, fallback)
        })
        .collect()
}

pub(super) fn field(p: &Program, id: usize, field: usize) -> String {
    let d = &p.structs[id];
    let source = &d.fields[field].name;
    if !d.linkage.is_internal() {
        return source.clone();
    }
    // Keep unchanged source identifiers wherever possible. A transformed
    // spelling lives in its own namespace so that it cannot shadow a field
    // written with that spelling.
    if available(source) && !d.fields[..field].iter().any(|other| other.name == *source) {
        source.clone()
    } else {
        format!("pv_field{field}_{}", stem(source))
    }
}
