//! Project a literal bound from the checked declaration. No normalization,
//! unfolding, term construction or search. Core checks the same gives at
//! each return with the actual result snapshot substituted for sig.result.
use proverb_core::chapter13::{
    self as c,
    terms::{Terms, View},
};
use proverb_store::terms::Store;
use std::num::NonZeroU32;

pub(super) fn result_limit(st: &Store, sig: &c::FnSig) -> Option<NonZeroU32> {
    let [(_, c::LogicalTy::Ty { r#type })] = sig.gives.as_slice() else {
        return None;
    };
    if sig.c_abi
        || sig.results != 0
        || !sig.generic.is_empty()
        || !sig.needs.is_empty()
        || !sig.type_params.is_empty()
        || sig.params.iter().any(|p| p.0 == sig.result)
        || !matches!(
            sig.ret,
            c::FnResult::Owned {
                ty: c::Ty::Int {
                    width: 32,
                    signed: false,
                    size: false
                }
            }
        )
    {
        return None;
    }
    let app = |t| match st.tm_view(t) {
        View::App { f, a } => Some((f, a)),
        _ => None,
    };
    let is = |t, expected: &str, us: &[u32]| {
        matches!(st.tm_view(t), View::Const { name, levels }
            if st.name(name) == expected && st.items(levels) == us)
    };
    // Nat.le (Nat.succ (PSigma.fst Nat u32.fits r)) limit
    let (lhs, bound) = app(*r#type)?;
    let (le, value) = app(lhs)?;
    let (succ, snapshot) = app(value)?;
    let (projection, variable) = app(snapshot)?;
    let (fst_nat, fits) = app(projection)?;
    let (fst, nat) = app(fst_nat)?;
    let View::Nat { n } = st.tm_view(bound) else {
        return None;
    };
    if is(le, "Nat.le", &[])
        && is(succ, "Nat.succ", &[])
        && is(fst, "PSigma.fst", &[1, 0])
        && is(nat, "Nat", &[])
        && is(fits, "u32.fits", &[])
        && matches!(st.tm_view(variable), View::Var { x } if st.name(x) == sig.result)
    {
        st.name(n).parse().ok()
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::terms::mk;

    #[test]
    fn only_the_declared_unsigned_result_and_exact_strict_relation() {
        let st = &mut c::new_store();
        let mut sig: c::FnSig = serde_json::from_value(serde_json::json!({
            "typeParams": [], "generic": [], "params": [], "needs": [],
            "ret":{"owned":{"ty":{"int":{"width":32,"signed":false}}}},
            "result":"r", "gives": [], "scopeEnter":false,"scopeExit":false,
            "cAbi": false, "dropDef":false,"erased":false,"intrinsic":null
        }))
        .unwrap();
        let fst = mk::c(st, "PSigma.fst", &[1, 0]);
        let nat = mk::c(st, "Nat", &[]);
        let fits = mk::c(st, "u32.fits", &[]);
        let result = mk::var(st, "r");
        let snapshot = mk::apps(st, fst, [nat, fits, result]);
        let succ = mk::c(st, "Nat.succ", &[]);
        let next = mk::app(st, succ, snapshot);
        let le = mk::c(st, "Nat.le", &[]);
        for (lhs, n, expected) in [
            (snapshot, 512, None),
            (next, 0, None),
            (next, 1u64 << 32, None),
            (next, 512, Some(512)),
        ] {
            let limit = mk::nat(st, n);
            let r#type = mk::apps(st, le, [lhs, limit]);
            sig.gives = vec![("_".into(), c::LogicalTy::Ty { r#type })];
            assert_eq!(result_limit(st, &sig).map(NonZeroU32::get), expected);
        }
        sig.result = "other".into();
        assert_eq!(result_limit(st, &sig), None);
        sig.result = "r".into();
        sig.c_abi = true;
        assert_eq!(result_limit(st, &sig), None);
        sig.c_abi = false;
        sig.results = 1;
        assert_eq!(result_limit(st, &sig), None);
    }
}
