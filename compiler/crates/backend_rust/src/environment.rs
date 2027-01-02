//! Foreign callers can enter with non-default CPU controls. Even a Rust
//! prologue would be too early. Emit one assembly-only entry per symbol,
//! and call the ordinary Rust implementation after establishing defaults.
use crate::{Result, integer, name};
use proverb_source_print::leaf;
use proverb_typed::{DeclKind, IntTy, Ty, TyId, TypedDecl};
use std::collections::{BTreeMap, BTreeSet};

const TARGETS: &str = r#"all(target_pointer_width = "64", any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))
))"#;

fn scalar(d: &TypedDecl, t: TyId) -> Option<&'static str> {
    match d.ty(t) {
        Ty::Bool => Some("bool"),
        Ty::Int(IntTy::U128 | IntTy::I128) => None,
        Ty::Int(i) => Some(integer(*i)),
        _ => None,
    }
}

/// Only one integer slot per argument. No
/// hidden result pointer, argument splitting or ABI conversions. Unsupported
/// exports disable the whole feature rather than publishing a partial ABI.
fn entry(d: &TypedDecl) -> Result<String> {
    let DeclKind::Fn(f) = &d.kind else {
        return Err("expected a function".into());
    };
    let path = d.path_of(d.path);
    let id = name(leaf(path))?;
    let unsupported = || {
        format!(
            "C entry `{id}` needs an adapter beyond eight scalar arguments and a scalar or unit result"
        )
    };
    let words = f.params.len();
    if words > 8
        || !f.ret_mode.is_val()
        || !f.attrs.c_abi
        || f.attrs.trusted
        || f.attrs.erased
        || f.attrs.erase
        || !f.needs.is_empty()
    {
        return Err(unsupported());
    }
    let mut params = Vec::new();
    let mut args = Vec::new();
    for (i, p) in f.params.iter().enumerate() {
        if !p.mode.is_val() {
            return Err(unsupported());
        }
        let ty = scalar(d, p.ty).ok_or_else(unsupported)?;
        params.push(format!("a{i}: {ty}"));
        args.push(format!("a{i}"));
    }
    let ret = match d.ty(f.ret) {
        Ty::Tuple(ts) if ts.is_empty() => "",
        _ => scalar(d, f.ret).ok_or_else(unsupported)?,
    };
    let result = if ret.is_empty() {
        String::new()
    } else {
        format!(" -> {ret}")
    };
    let params = params.join(", ");
    let args = args.join(", ");
    let (_, target) = path.split_once("::").ok_or_else(unsupported)?;
    Ok(format!(
        r#"
// SAFETY: the header reserves this name. The C caller supplies valid
// arguments. The trampoline preserves the C registers and stack and calls
// a non-unwinding body with the identical scalar signature.
#[unsafe(no_mangle)]
#[unsafe(naked)]
unsafe extern "C" fn {id}({params}){result} {{
    enter!({id}::call, {words});
}}

mod {id} {{
    pub(super) extern "C" fn call({params}){result} {{
        crate::{target}({args})
    }}
}}
"#
    ))
}

pub struct Adapters {
    pub code: String,
    pub(super) modules: BTreeSet<Vec<String>>,
}

pub fn adapters<'a>(
    trees: &[TypedDecl],
    exports: impl Iterator<Item = &'a str>,
) -> Result<Adapters> {
    let mut candidates = BTreeMap::new();
    for d in trees {
        if matches!(&d.kind, DeclKind::Fn(f) if f.attrs.c_abi) {
            let id = leaf(d.path_of(d.path));
            if candidates.insert(id, d).is_some() {
                return Err(format!("ambiguous C adapter for `{id}`"));
            }
        }
    }
    let mut entries = String::new();
    let mut modules = BTreeSet::new();
    for symbol in exports {
        let d = candidates
            .get(symbol)
            .ok_or_else(|| format!("no matching C entry for `{symbol}`"))?;
        entries.push_str(&entry(d)?);
        // The root adapter can already see every immediate child of
        // the crate root. Record only deeper ancestors of verified entries.
        let (parent, _) = d.path_of(d.path).rsplit_once("::").ok_or("missing crate")?;
        let mut module = Vec::new();
        for part in parent.split("::").skip(1) {
            module.push(part.to_owned());
            if module.len() > 1 {
                modules.insert(module.clone());
            }
        }
    }
    if entries.is_empty() {
        return Err("no named C entries".into());
    }
    let controls = include_str!("environment.rs.in");
    let code = format!(
        r#"
#[cfg(not({TARGETS}))]
compile_error!("Proverb C entries require CPU control support for this target");

#[cfg({TARGETS})]
mod entries {{
    {controls}
    {entries}
}}
"#
    );
    Ok(Adapters { code, modules })
}
