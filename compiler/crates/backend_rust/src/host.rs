//! Imports supplied by the final C host. A reference to a foreign object
//! borrows a local handle. Rust never forms a reference to the C++ object
//! itself, whose size, alignment and interior mutability are unknown.
use crate::{Item, Result, environment::scalar, name, sigil};
use proverb_source_print::leaf;
use proverb_syntax::{Kind, Node};
use proverb_typed::{DeclKind, FnDecl, Mode, Ty, TyId, TypedDecl};
use std::collections::BTreeMap;

pub(super) type Records<'a> = BTreeMap<&'a str, &'a TypedDecl>;

pub(super) fn object<'a>(d: &'a TypedDecl, t: TyId, records: &Records<'_>) -> Option<&'a str> {
    let Ty::Adt {
        path,
        args,
        indices,
    } = d.ty(t)
    else {
        return None;
    };
    let path = d.path_of(*path);
    let DeclKind::Struct(s) = &records.get(path)?.kind else {
        return None;
    };
    (args.is_empty() && indices.is_empty() && s.foreign_object && s.fields.is_empty())
        .then_some(path)
}

pub(super) fn handle(d: &TypedDecl, t: TyId, records: &Records<'_>) -> Option<TyId> {
    let Ty::Adt {
        path,
        args,
        indices,
    } = d.ty(t)
    else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    (d.path_of(*path) == "std::ffi::Foreign"
        && indices.is_empty()
        && object(d, *inner, records).is_some())
    .then_some(*inner)
}

pub(super) fn shared_root(d: &TypedDecl, mode: Mode, t: TyId) -> bool {
    mode == Mode::Shr
        && matches!(d.ty(t), Ty::Adt { path, args, indices }
        if args.is_empty() && indices.is_empty() && matches!(d.path_of(*path),
        "std::heap::Heap" | "foundation::perm::Abort"))
}

pub(super) fn permission_use(node: Node<'_>, text: &str) -> bool {
    let Some(tree) = node.child(Kind::UseTree) else {
        return false;
    };
    let parts: Vec<_> = tree.children().collect();
    let [root, _, module, _, group] = parts.as_slice() else {
        return false;
    };
    if root.text(text) != "std" || module.text(text) != "perm" || group.kind() != Kind::ImportList {
        return false;
    }
    let mut rights = group
        .children()
        .filter(|n| n.kind() == Kind::UseTree)
        .peekable();
    rights.peek().is_some() && rights.all(|n| matches!(n.text(text), "Heap" | "Abort"))
}

impl Item<'_, '_> {
    pub(super) fn import(&mut self, f: &FnDecl, node: Node<'_>) -> Result<String> {
        let d = self.decl;
        let id = name(leaf(d.path_of(d.path)))?;
        let unsupported = || format!("unsupported C import `{id}`");
        let reason = node
            .child(Kind::TrustedNote)
            .and_then(|n| n.child(Kind::Str))
            .and_then(|n| proverb_syntax::lex::string_value(n.text(&self.file.text)))
            .ok_or_else(unsupported)?;
        if !f.attrs.trusted
            || !f.attrs.c_abi
            || f.body.is_some()
            || !f.ret_mode.is_val()
            || !f.type_params.is_empty()
            || !f.generic.is_empty()
            || !f.gives.is_empty()
            || !f.opaque.is_empty()
            || !f.logical_results.is_empty()
            || !f.ret_places.is_empty()
            || f.needs
                .iter()
                .any(|n| !shared_root(d, n.mode, n.ty) || n.after.is_some())
        {
            return Err(unsupported());
        }
        let result = handle(d, f.ret, self.records);
        let (ret, raw_ret, wrap) = if let Some(object) = result {
            let ty = self.ty(object)?;
            (format!(" -> {ty}"), " -> *mut core::ffi::c_void".into(), ty)
        } else {
            let ret = match d.ty(f.ret) {
                Ty::Tuple(ts) if ts.is_empty() => String::new(),
                _ => format!(" -> {}", scalar(d, f.ret).ok_or_else(unsupported)?),
            };
            (ret.clone(), ret, String::new())
        };
        let mut params = Vec::new();
        let mut raw = Vec::new();
        let mut args = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let local = name(&f.locals[p.local.0 as usize].name)?;
            params.push(format!("{local}: {}{}", sigil(p.mode), self.ty(p.ty)?));
            let mutable = p.mode == Mode::Mut;
            let ptr = if mutable { "*mut" } else { "*const" };
            if p.mode.is_val() && handle(d, p.ty, self.records).is_some() {
                raw.push(format!("a{i}: *mut core::ffi::c_void"));
                args.push(format!("{local}.0"));
            } else if p.mode.is_val() {
                raw.push(format!(
                    "a{i}: {}",
                    scalar(d, p.ty).ok_or_else(unsupported)?
                ));
                args.push(local.to_owned());
            } else if let Ty::Slice(elem) = d.ty(p.ty) {
                raw.push(format!(
                    "a{i}: {ptr} {}",
                    scalar(d, *elem).ok_or_else(unsupported)?
                ));
                raw.push(format!("n{i}: usize"));
                let method = if mutable { "as_mut_ptr" } else { "as_ptr" };
                args.push(format!("{local}.{method}()"));
                args.push(format!("{local}.len()"));
            } else if object(d, p.ty, self.records).is_some() {
                raw.push(format!("a{i}: {ptr} core::ffi::c_void"));
                args.push(format!("{local}.0"));
            } else {
                return Err(unsupported());
            }
        }
        let reason = reason.split_whitespace().collect::<Vec<_>>().join(" ");
        self.note(d.node, &format!("final host must supply `{id}`: {reason}"));
        let invoke = format!("unsafe {{ __proverb_call({}) }}", args.join(", "));
        let call = if wrap.is_empty() {
            invoke
        } else {
            format!("{wrap}({invoke})")
        };
        let params = params.join(", ");
        let raw = raw.join(", ");

        Ok(format!(
            r#"
fn {id}({params}){ret} {{
    unsafe extern "C" {{
        #[link_name = "{id}"]
        fn __proverb_call({raw}){raw_ret};
    }}
    // SAFETY: the checked C prototype matches. Loans cover this call.
    // The host must preserve the foreign frame and CPU controls.
    // Trusted declaration: {reason}
    {call}
}}
"#
        ))
    }
}
