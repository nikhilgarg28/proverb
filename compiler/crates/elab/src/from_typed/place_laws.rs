//! Check concrete place laws against the selected implementation. The
//! ordinary logic checker still admits the law bodies. Neither a function
//! named load_ok nor a place witness alone can authorize an access.
use super::{Env, R, SourceError, SourceMessage, Store, Tree, Types, Unsupported, c, t};
use c::Ty;
use c::kernel::Kernel;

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
        fns: p.fns.clone(),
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
        verify(st, env, &k, imp, law, write)?;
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
    let rules = c::place_laws::Rules::discover(k.program()).ok_or_else(invalid)?;
    if rules.predicate(write) != *path || !rules.for_issuer(st, k, imp, &issuer) {
        return Err(invalid());
    }
    Ok(())
}
