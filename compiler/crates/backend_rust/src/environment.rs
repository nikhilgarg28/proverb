//! Foreign callers can enter with non-default CPU controls. Even a Rust
//! prologue would be too early. Emit one assembly-only entry per symbol,
//! and call the ordinary Rust implementation after establishing defaults.
use crate::{Result, integer, name, storage};
use proverb_source_print::leaf;
use proverb_typed::{DeclKind, IntTy, Ty, TyId, TypedDecl};
use std::collections::BTreeMap;

const TARGETS: &str = r#"all(target_pointer_width = "64", any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))
))"#;

pub(super) fn scalar(d: &TypedDecl, t: TyId) -> Option<&'static str> {
    match d.ty(t) {
        Ty::Bool => Some("bool"),
        Ty::Int(IntTy::U128 | IntTy::I128) => None,
        Ty::Int(i) => Some(integer(*i)),
        _ => None,
    }
}

// Integer-only repr(C) records are classified as INTEGER or MEMORY
// on SysV. On ARM64 any indirect result address uses the dedicated x8.
fn record(d: &TypedDecl, t: TyId, records: &BTreeMap<&str, &TypedDecl>) -> Option<String> {
    let Ty::Adt {
        path,
        args,
        indices,
    } = d.ty(t)
    else {
        return None;
    };
    let path = d.path_of(*path);
    let decl = records.get(path)?;
    let DeclKind::Struct(info) = &decl.kind else {
        return None;
    };
    if !args.is_empty()
        || !indices.is_empty()
        || !info.c_abi
        || info.fields.is_empty()
        || !info
            .fields
            .iter()
            .all(|f| scalar(decl, f.ty).is_some() || record(decl, f.ty, records).is_some())
    {
        return None;
    }
    Some(format!("crate::{}", path.split_once("::")?.1))
}

// A zero-length loan can arrive with any pointer. In particular, even
// forming a Rust slice of length zero from a null pointer is invalid.
fn slice(i: usize, mutable: bool) -> String {
    let borrow = if mutable { "&mut " } else { "&" };
    let method = if mutable {
        "from_raw_parts_mut"
    } else {
        "from_raw_parts"
    };
    format!(
        r#"
        let a{i} = if n{i} == 0 {{
            {borrow}[]
        }} else {{
            // SAFETY: foreign.caller requires a live, aligned, initialized
            // array of this length and excludes conflicts for the whole loan.
            unsafe {{ core::slice::{method}(a{i}, n{i}) }}
        }};
"#
    )
}

fn entry(d: &TypedDecl, records: &BTreeMap<&str, &TypedDecl>) -> Result<String> {
    let DeclKind::Fn(f) = &d.kind else {
        return Err("expected a function".into());
    };
    let path = d.path_of(d.path);
    let id = name(leaf(path))?;
    let unsupported = || {
        format!(
            "unsupported C entry `{id}`. Expected scalar or slice parameters and a plain result"
        )
    };
    if !(f.ret_mode.is_val()
        || f.ret_mode == proverb_typed::Mode::Shr
            && (matches!(d.ty(f.ret), Ty::Slice(_))
                || crate::host::object(d, f.ret, records).is_some()))
        || !f.attrs.c_abi
        || f.attrs.trusted
        || f.attrs.erased
        || f.attrs.erase
        || f.needs
            .iter()
            .any(|n| n.after.is_some() || !crate::host::shared_root(d, n.mode, n.ty))
    {
        return Err(unsupported());
    }
    let mut params = Vec::new();
    let mut args = Vec::new();
    let mut setup = String::new();
    for (i, p) in f.params.iter().enumerate() {
        if p.mode.is_val() && storage::boxed(d, p.ty, records).is_some() {
            params.push(format!("a{i}: *mut core::ffi::c_void"));
            setup.push_str(&format!(
                r#"
        // SAFETY: foreign.caller returns exactly one unconsumed pointer
        // from this library's Box::into_raw, with sole ownership.
        let a{i} = unsafe {{ Box::from_raw(a{i}.cast()) }};
"#
            ));
        } else if p.mode.is_val() {
            let ty = scalar(d, p.ty).ok_or_else(unsupported)?;
            params.push(format!("a{i}: {ty}"));
        } else if let Ty::Slice(elem) = d.ty(p.ty) {
            let ty = scalar(d, *elem).ok_or_else(unsupported)?;
            let mutable = p.mode == proverb_typed::Mode::Mut;
            let ptr = if mutable { "*mut" } else { "*const" };
            params.push(format!("a{i}: {ptr} {ty}"));
            params.push(format!("n{i}: usize"));
            setup.push_str(&slice(i, mutable));
        } else if let Some(path) = storage::owned(d, p.ty, records) {
            let target = path.split_once("::").ok_or_else(unsupported)?.1;
            let mutable = p.mode == proverb_typed::Mode::Mut;
            let ptr = if mutable { "*mut" } else { "*const" };
            let borrow = crate::sigil(p.mode);
            params.push(format!("a{i}: {ptr} core::ffi::c_void"));
            setup.push_str(&format!(
                r#"
        // SAFETY: foreign.caller lends a live object created here and
        // excludes conflicting accesses throughout this loan.
        let a{i} = unsafe {{ {borrow}*a{i}.cast::<crate::{target}>() }};
"#
            ));
        } else if let Some(path) = crate::host::object(d, p.ty, records) {
            let target = path.split_once("::").ok_or_else(unsupported)?.1;
            let mutable = p.mode == proverb_typed::Mode::Mut;
            let ptr = if mutable { "*mut" } else { "*const" };
            params.push(format!("a{i}: {ptr} core::ffi::c_void"));
            let borrow = crate::sigil(p.mode);
            args.push(format!("{borrow}crate::{target}(a{i} as *mut _)"));
            continue;
        } else {
            return Err(unsupported());
        }
        args.push(format!("a{i}"));
    }
    let slots = params.len();
    let (_, target) = path.split_once("::").ok_or_else(unsupported)?;
    let mut call = format!("crate::{target}({})", args.join(", "));
    let (result, words) = if slots > 8 {
        return Err(format!(
            "too many integer argument slots for C entry `{id}`"
        ));
    } else if matches!(d.ty(f.ret), Ty::Tuple(ts) if ts.is_empty()) {
        (String::new(), slots.to_string())
    } else if storage::boxed(d, f.ret, records).is_some() {
        call = format!("Box::into_raw({call}).cast()");
        (" -> *mut core::ffi::c_void".to_owned(), slots.to_string())
    } else if let Ty::Slice(elem) = d.ty(f.ret)
        && f.ret_mode == proverb_typed::Mode::Shr
    {
        let elem = scalar(d, *elem).ok_or_else(unsupported)?;
        call = format!(
            "let value = {call};\ncrate::proverb_c_api::View {{ ptr: value.as_ptr(), len: value.len() }}"
        );
        (
            format!(" -> crate::proverb_c_api::View<{elem}>"),
            slots.to_string(),
        )
    } else if f.ret_mode == proverb_typed::Mode::Shr
        && crate::host::object(d, f.ret, records).is_some()
    {
        call = format!("{call}.0");
        (" -> *const core::ffi::c_void".to_owned(), slots.to_string())
    } else if let Some(ret) = scalar(d, f.ret) {
        (format!(" -> {ret}"), slots.to_string())
    } else if let Some(ret) = record(d, f.ret, records)
        && slots < 8
    {
        // A SysV indirect return shifts the integer arguments one slot.
        (
            format!(" -> {ret}"),
            format!("{slots} + (core::mem::size_of::<{ret}>() > 16) as usize"),
        )
    } else {
        return Err(unsupported());
    };
    let params = params.join(", ");
    Ok(format!(
        r#"
// SAFETY: the header reserves this name. The C caller supplies valid
// arguments. The trampoline preserves the C registers and stack and calls
// a non-unwinding body with the identical C signature.
#[unsafe(no_mangle)]
#[unsafe(naked)]
unsafe extern "C" fn {id}({params}){result} {{
    enter!({id}::call, {words});
}}

mod {id} {{
    pub(super) unsafe extern "C" fn call({params}){result} {{
        {setup}
        {call}
    }}
}}
"#
    ))
}

pub fn adapters<'a>(trees: &[TypedDecl], exports: impl Iterator<Item = &'a str>) -> Result<String> {
    let mut candidates = BTreeMap::new();
    let mut records = BTreeMap::new();
    for d in trees {
        if matches!(d.kind, DeclKind::Struct(_)) {
            records.insert(d.path_of(d.path), d);
        }
        if matches!(&d.kind, DeclKind::Fn(f) if f.attrs.c_abi) {
            let id = leaf(d.path_of(d.path));
            if candidates.insert(id, d).is_some() {
                return Err(format!("ambiguous C adapter for `{id}`"));
            }
        }
    }
    let mut entries = String::new();
    for symbol in exports {
        let d = candidates
            .get(symbol)
            .ok_or_else(|| format!("no matching C entry for `{symbol}`"))?;
        entries.push_str(&entry(d, &records)?);
    }
    if entries.is_empty() {
        return Err("no named C entries".into());
    }
    let controls = include_str!("environment.rs.in");
    Ok(format!(
        r#"
#[cfg(not({TARGETS}))]
compile_error!("Proverb C entries require CPU control support for this target");

#[repr(C)]
struct View<T> {{ ptr: *const T, len: usize }}

#[cfg({TARGETS})]
mod entries {{
    {controls}
    {entries}
}}
"#
    ))
}
