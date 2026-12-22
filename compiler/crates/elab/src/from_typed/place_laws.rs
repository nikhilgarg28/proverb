//! Check concrete place laws against the selected implementation. The
//! ordinary logic checker still admits the law bodies. Neither a function
//! named load_ok nor a place witness alone can authorize an access.
use super::{Env, R, SourceError, SourceMessage, Store, Tree, Types, Unsupported, c, t};
use c::kernel::Kernel;
use c::terms::mk;
use c::{LogicalTy, Ty};

fn failure(d: &t::TypedDecl, message: &'static str) -> Unsupported {
    Unsupported {
        node: d.node,
        file: Some(d.file),
        internal: false,
        construct: message.into(),
        diagnostic: Some(SourceError {
            file: d.file,
            code: 312,
            message: SourceMessage::Plain(message),
            help: "Prove load_ok for the permission's actual holdings. For PlaceMut, prove store_ok at the result of set and preserve every unrelated field.".into(),
        }),
    }
}

pub(super) fn check(
    st: &mut Store,
    env: &Env,
    decls: &[impl Tree],
    sites: &[(usize, &t::TypedDecl)],
    base: &c::Program,
    p: &mut c::Program,
) -> R<()> {
    if sites.is_empty() {
        return Ok(());
    }
    // Use the completed declarations, including dependencies and the
    // implementation's actual proof definitions, before runtime lowering.
    let context = c::Program {
        pointer_width: p.pointer_width,
        inductives: p.inductives.clone(),
        definitions: std::mem::take(&mut p.definitions),
        structs: p.structs.clone(),
        enums: p.enums.clone(),
        traits: p.traits.clone(),
        impls: p.impls.clone(),
        ..Default::default()
    }
    .after(base);
    let k = Kernel::new(st, &context);
    for &(i, site) in sites {
        let imp = &p.impls[i];
        let write = imp.r#trait == "foundation::mem::PlaceMut";
        let Ty::Named { name, .. } = &imp.ty else {
            return Err(failure(site, "place laws need a named permission"));
        };
        let member = if write { "store_ok" } else { "load_ok" };
        let path = format!("{name}::{member}");
        let law = decls
            .iter()
            .map(|d| d.borrow())
            .find(|d| d.path_of(d.path) == path)
            .ok_or_else(|| {
                failure(
                    site,
                    if write {
                        "missing store_ok for this mutable place"
                    } else {
                        "missing load_ok for this place"
                    },
                )
            })?;
        let scoped = k.scoped(imp.type_params.clone());
        verify(st, env, &scoped, imp, law, write)?;
    }
    drop(k);
    p.definitions = context
        .definitions
        .into_suffix(base.definitions.len())
        .collect();
    Ok(())
}

fn verify(
    st: &mut Store,
    env: &Env,
    k: &Kernel<'_>,
    imp: &c::Impl,
    d: &t::TypedDecl,
    write: bool,
) -> R<()> {
    let invalid = || {
        failure(
            d,
            "this law does not prove access at the place's computed stake",
        )
    };
    let t::DeclKind::LogicFn(f) = &d.kind else {
        return Err(invalid());
    };
    if f.body.is_none() || !f.needs.is_empty() {
        return Err(invalid());
    }
    let t::Ty::Proof(id) = d.ty(f.ret) else {
        return Err(invalid());
    };
    let expr = d.term(*id);
    let t::ExprKind::Call { callee, .. } = &expr.kind else {
        return Err(invalid());
    };
    let predicate = if write {
        "mem.write_law"
    } else {
        "mem.read_law"
    };
    let path = env.place_predicates.get(predicate).ok_or_else(invalid)?;
    if d.path_of(callee.item) != path {
        return Err(invalid());
    }
    let [issuer, content] = callee.types.as_slice() else {
        return Err(invalid());
    };
    let t::Ty::Snap(cell) = d.ty(*content) else {
        return Err(invalid());
    };
    let tys = Types::new(env, d);
    let issuer = tys.ty(st, d.node, *issuer)?;
    if imp.args != [tys.ty(st, d.node, *cell)?] {
        return Err(invalid());
    }
    let mut locals = k.scope_context(st);
    locals.extend(imp.indices.iter().cloned());
    let mut bind = |st: &mut Store, name: &str, ty: LogicalTy| {
        locals.push((name.to_string(), ty));
        mk::var(st, name)
    };
    let snapshot = |key: &str| {
        imp.assoc_tys
            .iter()
            .find_map(|(n, t)| match t {
                Ty::Logical { ty } if n == key => Some(ty.clone()),
                _ => None,
            })
            .ok_or_else(invalid)
    };
    let owner = bind(st, "$owner", snapshot(super::RECEIVER_SNAPSHOT)?);
    let incoming = if write {
        Some(bind(st, "$incoming", snapshot("$argument_snapshot:0")?))
    } else {
        None
    };
    let proof = mk::var(st, "$ready");
    let access = env
        .place_access(k, st, &issuer, imp, [owner, proof], incoming)
        .ok_or_else(invalid)?;
    locals.push((
        "$ready".into(),
        LogicalTy::Ty {
            r#type: access.ready,
        },
    ));
    if k.context_error(st, &locals).is_some() {
        return Err(invalid());
    }
    let cp = "foundation::typed::copyable";
    let copyable = c::tree::apps(c::tree::c(cp, &[]), tys.type_arg_terms(d.node, *cell)?);
    let mut actual = vec![access.before, access.address, access.value];
    actual.extend(incoming);
    actual.push(c::tree::id(st, &copyable));
    if let Some(replacement) = access.replacement {
        if !env.place_frame_converts(
            k,
            st,
            &locals,
            &issuer,
            &imp.ty,
            [owner, replacement.updated],
        ) {
            return Err(failure(d, "the place setter does not preserve its frame"));
        }
        actual.push(replacement.after);
    }
    // Only the selected predicate and its type arguments come from the
    // statement. Compute every value argument independently.
    let generic = tys.generic_args(expr.node, path, callee, None)?;
    let mut expected = c::tree::apps(
        c::tree::c(path, &[]),
        generic
            .into_iter()
            .chain(actual.iter().map(|v| c::tree::tree(st, *v))),
    );
    tys.specialize_large(&mut expected, 16);
    let goal = LogicalTy::Ty {
        r#type: c::tree::id(st, &expected),
    };
    let name = d.path_of(d.path);
    let mut args: Vec<_> = tys
        .own_generic_vars(name)
        .iter()
        .map(|x| mk::var(st, x))
        .collect();
    args.extend(imp.indices.iter().map(|(x, _)| mk::var(st, x)));
    args.push(owner);
    args.extend(incoming);
    args.push(proof);
    let law = mk::c(st, name, &[]);
    let applied = mk::apps(st, law, args);
    if !k.proof_type(st, &locals, &goal) || !k.has_type(st, &locals, &applied, &goal) {
        return Err(invalid());
    }
    Ok(())
}
